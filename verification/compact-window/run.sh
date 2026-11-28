#!/usr/bin/env bash
# Fresh hosted qualification using the previously checked compact source epoch.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

here="$(cd "$(dirname "$0")" && pwd)"
repo="$(git rev-parse --show-toplevel)"
work="$1"
out="$2"
mode="$3"
strict=75c200a9c90f96c5b67e468afd1d8a3afeda4188
conditional=c77d4f30451052bb2b6720275649be43e0762f71
historical="$RUNNER_TEMP/compact-historical-strict"
baseline="$RUNNER_TEMP/strict-r7-checkout"
source_sha="${SOURCE_SHA:?SOURCE_SHA must be the exact checked-out candidate}"

mkdir -p "$out"
record() { printf '%q ' "$@" >> "$out/commands.log"; printf '\n' >> "$out/commands.log"; }

if [[ "$mode" == prepare ]]; then
  test "$(git rev-parse HEAD)" = "$source_sha"
  test ! -e "$work"
  test ! -e "$historical"
  # Enough strict ancestry is fetched for its immutable historical validator.
  record git fetch --no-tags --depth 64 origin "$strict"
  git fetch --no-tags --depth 64 origin "$strict"
  git cat-file -e "$conditional^{commit}" || git fetch --no-tags --depth 1 origin "$conditional"
  record git worktree add --detach "$historical" "$strict"
  git worktree add --detach "$historical" "$strict"
  (
    cd "$historical"
    export GITHUB_SHA="$strict"
    record bash verification/opica-strict-step4/run.sh "$work" "$out/strict" prepare
    bash verification/opica-strict-step4/run.sh "$work" "$out/strict" prepare
  )
  record python "$here/stage.py" --repo "$repo" --historical "$historical" --stage "$work" --out "$out" --head "$source_sha"
  python "$here/stage.py" --repo "$repo" --historical "$historical" --stage "$work" --out "$out" --head "$source_sha"
  exit 0
fi

record python "$here/stage.py" --stage "$work" --out "$out" --verify-stage
python "$here/stage.py" --stage "$work" --out "$out" --verify-stage

if [[ "$mode" == source ]]; then
  record python "$here/test_controls.py"
  python "$here/test_controls.py" 2>&1 | tee "$out/controls.log"
  python -O "$here/test_controls.py" 2>&1 | tee "$out/controls-optimized.log"
  python "$historical/verification/opica-strict-step4/stage.py" --self-test
  python -O "$historical/verification/opica-strict-step4/stage.py" --self-test
  python "$historical/verification/opica-strict-step4/compare.py" --self-test
else
  locked="${COMPACT_LOCKED_RECEIPT:?source-lock receipt is required}"
  cmp "$locked" "$out/source.json"
  cd "$work"
  record python "$baseline/verification/opica-native-terminal/epoch.py" --out "$work" --verify-pins
  python "$baseline/verification/opica-native-terminal/epoch.py" --out "$work" --verify-pins 2>&1 | tee "$out/pins-before.log"
  lean --version > "$out/lean-version.log"
  toolbin="$(lean --print-prefix)/bin"
  export PATH="$toolbin:$PATH"
  test -x "$toolbin/leanchecker"
  if [[ -d .lake/build/lib/lean ]]; then
    test -z "$(find .lake/build/lib/lean -name '*.olean' -print -quit)"
  fi
  terminals=(Zeta23.RHReference.CompactWindowAdapter Zeta23.RHReference.CompactDisplacementAdapter)
  case "$mode" in
    common|independent)
      record lake build "${terminals[@]}" CompactWindowAudit.Core CompactWindowAudit.SmokeFixtures
      lake build "${terminals[@]}" CompactWindowAudit.Core CompactWindowAudit.SmokeFixtures 2>&1 | tee "$out/terminal.log"
      record lake env lean CompactWindowAudit/Expected.lean
      lake env lean CompactWindowAudit/Expected.lean 2>&1 | tee "$out/expected.log"
      export COMPACT_WINDOW_AUDIT_DIR="$out/smoke-audit"
      record lake env lean CompactWindowAudit/Smoke.lean
      lake env lean CompactWindowAudit/Smoke.lean 2>&1 | tee "$out/smoke.log"
      grep -F 'COMPACT_WINDOW_AUDIT_CONTROLS_PASS' "$out/smoke.log"
      export COMPACT_WINDOW_AUDIT_DIR="$out/audit"
      record lake env lean CompactWindowAudit/Roots.lean
      lake env lean CompactWindowAudit/Roots.lean 2>&1 | tee "$out/audit.log"
      test "$(grep -c COMPACT_WINDOW_ROOT_PASS "$out/audit.log")" = 5
      for terminal in "${terminals[@]}"; do
        record lake env leanchecker --verbose "$terminal"
        lake env leanchecker --verbose "$terminal" 2>&1 | tee -a "$out/stock-kernel.log"
        if [[ "$mode" == independent ]]; then
          record lake env leanchecker --fresh --verbose "$terminal"
          lake env leanchecker --fresh --verbose "$terminal" 2>&1 | tee -a "$out/fresh-kernel.log"
          printf 'COMPACT_FRESH_KERNEL_PASS %s\n' "$terminal" >> "$out/fresh-kernel.log"
        fi
      done
      ;;
    alternate-windows|alternate-displacement)
      test "$(id -u)" -ne 0
      test -x /usr/bin/bwrap
      test -x "$toolbin/leanexport"
      test -x "$toolbin/nanoda_bin"
      record bash "$baseline/verification/opica-native-terminal/checker-preflight.sh" "$out/checker"
      bash "$baseline/verification/opica-native-terminal/checker-preflight.sh" "$out/checker" 2>&1 | tee "$out/checker.log"
      export COMPARATOR_BWRAP=/usr/bin/bwrap
      route="${mode#alternate-}"
      record lake comparator --config "compact_comparator/$route.json"
      lake comparator --config "compact_comparator/$route.json" 2>&1 | tee "$out/$route-comparator.log"
      grep -F 'Running nanoda kernel on solution' "$out/$route-comparator.log"
      grep -F 'Your solution is okay!' "$out/$route-comparator.log"
      ;;
    *) printf 'Unknown compact qualification mode: %s\n' "$mode" >&2; exit 2 ;;
  esac
  record python "$baseline/verification/opica-native-terminal/epoch.py" --out "$work" --verify-pins
  python "$baseline/verification/opica-native-terminal/epoch.py" --out "$work" --verify-pins 2>&1 | tee "$out/pins-after.log"
  cmp "$locked" "$out/source.json"
fi

record python "$here/stage.py" --stage "$work" --out "$out" --verify-stage
python "$here/stage.py" --stage "$work" --out "$out" --verify-stage
python "$here/evidence.py" receipt "$mode" "$out"
