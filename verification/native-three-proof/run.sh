#!/usr/bin/env bash
set -euo pipefail

verify_dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(git -C "$verify_dir" rev-parse --show-toplevel)"
head= route= stage= out= phase=
while (( $# )); do
  case "$1" in
    --route) route="$2"; shift 2 ;;
    --stage) stage="$2"; shift 2 ;;
    --out) out="$2"; shift 2 ;;
    --head) head="$2"; shift 2 ;;
    --phase) phase="$2"; shift 2 ;;
    *) printf 'Unknown flag %s\n' "$1" >&2; exit 2 ;;
  esac
done
: "${head:?missing --head}" "${route:?missing --route}" "${stage:?missing --stage}" \
  "${out:?missing --out}" "${phase:?missing --phase}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
stage="$(cd "$stage" && pwd)"

case "$route" in
  windows|displacement) routes=("$route") ;;
  both)
    if [[ "$phase" != common ]]; then
      printf 'Only common qualification can share a build\n' >&2
      exit 2
    fi
    routes=(windows displacement)
    ;;
  *)
    printf 'Unknown mandatory route %s\n' "$route" >&2
    exit 2
    ;;
esac

record() {
  local status=0
  printf '%q ' "$@" >> "$out/commands.log"
  printf '\n' >> "$out/commands.log"
  "$@" || status=$?
  printf '%s\n' "$status" >> "$out/command-status.log"
  return "$status"
}

verify_source() {
  (
    cd "$repo"
    record python "$verify_dir/frontier.py" verify "$stage" "$out" "$head"
  )
}

check_locks() {
  cmp "${NATIVE_THREE_PROOF_LOCKED_RECEIPT:?missing locked source receipt}" "$out/frontier-source.json"
  if (( ${#routes[@]} == 2 )); then
    cmp "${NATIVE_THREE_PROOF_DISPLACEMENT_RECEIPT:?missing displacement lock}" "$out/frontier-source.json"
  fi
}

case "$phase" in
  source)
    verify_source
    python "$verify_dir/evidence.py" receipt "$phase" "$route" "$out" "$head"
    exit
    ;;
  aggregate)
    record python "$verify_dir/evidence.py" aggregate "$route" "$out" "$head"
    exit
    ;;
  common|independent|alternate) ;;
  *) printf 'Unknown phase %s\n' "$phase" >&2; exit 2 ;;
esac

verify_source
check_locks
cd "$stage"
lean --version > "$out/lean-version.log"
grep -F 'version 4.35.0,' "$out/lean-version.log"
export PATH="$(lean --print-prefix)/bin:$PATH"
pin_checker="$RUNNER_TEMP/strict-r7-checkout/verification/opica-native-terminal/epoch.py"
record python "$pin_checker" --out "$stage" --verify-pins 2>&1 | tee "$out/pins-before.log"
project_objects=.lake/build/lib/lean
if [[ -d "$project_objects" ]]; then
  test -z "$(find "$project_objects" -name '*.olean' -print -quit)"
fi

if [[ "$phase" == alternate ]]; then
  test "$(id -u)" -ne 0
  test -x /usr/bin/bwrap
  test -x "$(command -v leanexport)"
  test -x "$(command -v nanoda_bin)"
  export COMPARATOR_BWRAP=/usr/bin/bwrap
  record bash "$RUNNER_TEMP/strict-r7-checkout/verification/opica-native-terminal/checker-preflight.sh" \
    "$out/checker" 2>&1 | tee "$out/checker.log"
  record /usr/bin/time -v lake comparator --config "native_three_comparator/$route.json" \
    2>&1 | tee "$out/terminal-comparator.log"
  grep -F 'Running nanoda kernel on solution' "$out/terminal-comparator.log"
  grep -F 'Your solution is okay!' "$out/terminal-comparator.log"
else
  record /usr/bin/time -v lake build Zeta23.RHReference.NativeDirectWindowAdapter \
    Zeta23.RHReference.NativeDirectDisplacementAdapter Zeta23.OPICANativeTerminal.AuditCore \
    2>&1 | tee "$out/build.log"
  record lake env lean "$verify_dir/ExpectedTypes.lean" 2>&1 | tee "$out/expected-types.log"
  record lake env lean "$verify_dir/PoleDataControls.lean" 2>&1 | tee "$out/pole-controls.log"
  audit_src="$out/checker-source"
  mkdir -p "$audit_src" "$project_objects"
  cp "$verify_dir/RouteAudit.lean" "$verify_dir/RouteRoots.lean" "$audit_src/"
  record lake env lean -R "$audit_src" -o "$project_objects/RouteAudit.olean" "$audit_src/RouteAudit.lean"
  record lake env lean -R "$audit_src" -o "$project_objects/RouteRoots.olean" "$audit_src/RouteRoots.lean"
fi

check_route() {
  local module root lane audit_src="$out/checker-source"
  case "$route" in
    windows)
      module=Zeta23.RHReference.NativeDirectWindowAdapter
      root=Zeta23.RHReference.riemannHypothesis_native_direct_windows
      lane=p2
      ;;
    displacement)
      module=Zeta23.RHReference.NativeDirectDisplacementAdapter
      root=Zeta23.RHReference.riemannHypothesis_native_direct_displacement
      lane=p3
      ;;
    *) exit 2 ;;
  esac
  cat > "$audit_src/Check.lean" <<EOF
import $module
import RouteRoots

example : RiemannHypothesis := $root
set_option maxHeartbeats 0 in
run_cmd NativeThreeProofAudit.runLane "literal"
set_option maxHeartbeats 0 in
run_cmd NativeThreeProofAudit.runLane "$lane"
EOF
  export NATIVE_THREE_PROOF_AUDIT_DIR="$out/audit"
  record lake env lean -R "$audit_src" "$audit_src/Check.lean" 2>&1 | tee "$out/audit.log"
  record lake env leanchecker --verbose "$module" 2>&1 | tee "$out/stock-kernel.log"
  if [[ "$phase" == independent ]]; then
    record lake env leanchecker --fresh --verbose "$module" 2>&1 | tee "$out/fresh-kernel.log"
  fi
}

primary="$out"
if (( ${#routes[@]} == 2 )); then
  # Copy only common preparation evidence. Each route starts without any
  # declaration audit, stock replay, command results for the route, or job.json.
  test ! -e "$primary-displacement"
  cp -a -- "$primary" "$primary-displacement"
fi

for route in "${routes[@]}"; do
  if (( ${#routes[@]} == 2 )) && [[ "$route" == displacement ]]; then
    out="$primary-displacement"
  fi
  if [[ "$phase" != alternate ]]; then
    check_route
  fi
  record python "$pin_checker" --out "$stage" --verify-pins 2>&1 | tee "$out/pins-after.log"
  verify_source
  check_locks
  python "$verify_dir/evidence.py" receipt "$phase" "$route" "$out" "$head"
done
