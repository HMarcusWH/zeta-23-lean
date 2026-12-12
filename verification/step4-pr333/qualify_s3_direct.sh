#!/usr/bin/env bash
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here="$repo/verification/step4-pr333"
mode=$1
stage=$(realpath -m "$2")
out=$(realpath -m "$3")
[[ "$out" != "$stage" && "$out" != "$stage/"* ]]
export PYTHONDONTWRITEBYTECODE=1
case "$mode" in
  prepare)
    mkdir -p "$out"
    r23=994a89572452c01085e1528adc279c7cc4c514e1
    checkout=$(mktemp -d "${RUNNER_TEMP:-/tmp}/r23-s3.XXXXXX")
    git worktree add --detach "$checkout" "$r23"
    (
      cd "$checkout"
      export STEP4_REPLAY_SCOPE=continuation-intake-core
      export STEP4_REPLAY_PURPOSE=stock
      export STEP4_SUCCESSOR_EXPECTED_FREEZE=ac1f14e833d7067f0b1ebb78a238163023cd94d4
      bash verification/step4-pr333/prepare_successor.sh compact "$stage" "$out/r23"
    )
    python3 -B "$here/s3_direct.py" prepare "$stage" "$out"
    ;;
  stock)
    cd "$stage"
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
    lean --version | tee "$out/compiler.log"
    grep -Fq 'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/compiler.log"
    printf '%s\n' 'import Mathlib' > "$out/MathlibImport.lean"
    if ! lake env lean "$out/MathlibImport.lean"; then
      lake exe cache get Mathlib || true
      if ! lake env lean "$out/MathlibImport.lean"; then
        lake build +Mathlib
        lake env lean "$out/MathlibImport.lean"
      fi
    fi
    test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
    python3 -B "$here/s3_direct.py" stock "$stage" "$out"
    ;;
  alternate)
    cd "$stage"
    toolbin="$(lean --print-prefix)/bin"
    export PATH="$toolbin:$PATH" COMPARATOR_BWRAP=/usr/bin/bwrap
    bash "$repo/verification/opica-native-terminal/checker-preflight.sh" "$out/checker-preflight"
    mkdir -p "$out/objects"
    targets=(Quot Quot.mk Quot.lift Quot.ind s3_direct_check_enough s3_direct_check_family
      s3_direct_check_terminal propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow
      Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
      String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
    for module in S3Challenge S3Solution; do
      lake env lean -j1 --root="$out" -o "$out/objects/$module.olean" "$out/$module.lean"
      lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
        _ "$out/objects" "$module" -- "${targets[@]}" > "$out/$module.ndjson"
    done
    lake comparator --config "$out/s3-comparator.json" --challenge-from-export="$out/S3Challenge.ndjson" \
      --solution-from-export="$out/S3Solution.ndjson" | tee "$out/s3-comparator.log"
    for marker in 'Running nanoda kernel on solution' 'nanoda kernel accepts the solution' \
        'Running Lean default kernel on solution' 'Lean default kernel accepts the solution' 'Your solution is okay!'; do
      grep -Fxq "$marker" "$out/s3-comparator.log"
    done
    sha256sum "$out/"{S3Challenge,S3Solution}.ndjson "$out/s3-comparator.log" > "$out/s3-alternate.sha256"
    # These multi-gigabyte exports are reproducible from the locked inputs.
    rm -- "$out/S3Challenge.ndjson" "$out/S3Solution.ndjson"
    ;;
  closure)
    python3 -B "$here/s3_direct.py" closure "$stage" "$out"
    gzip -f "$out/s3-closure.jsonl"
    ;;
  *) exit 2 ;;
esac
