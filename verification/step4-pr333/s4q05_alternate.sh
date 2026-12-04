#!/usr/bin/env bash
# Run the pinned stock and Nanoda comparator on the exact frozen S4.Q05 proposition.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
stage=$(realpath "$1")
stock=$(realpath "$2")
out="$stock/s4q05-alternate"
test ! -e "$out"
mkdir -p "$out/objects"
source_module=Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualHeight
source_file=Zeta23Arithmetic/Research/Step4Compression/S4Q/ActualHeight.lean
root=Zeta23Arithmetic.Research.Step4Compression.S4Q.heightLe_volume_rows_of_quotient_receipt
fixture_module=Step4PR333Expected.QuotientHeightExpected
fixture_file=Step4PR333Expected/QuotientHeightExpected.lean
expected=Step4PR333Expected.QuotientHeight.Height
object=".lake/build/lib/lean/${source_file%.lean}.olean"
fixture_object=".lake/build/lib/lean/${fixture_file%.lean}.olean"
python3 -B verification/step4-pr333/s4q05_qualification.py closure "$stage" "$stock"
cd "$stage"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test "$(jq -er '.packages[] | select(.name == "mathlib") | .rev' lake-manifest.json)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(sha256sum "$object" | cut -d ' ' -f1)" = "$(jq -er .module_object_sha256 "$stock/s4q05-dependency-closure.json")"
test "$(sha256sum "$fixture_object" | cut -d ' ' -f1)" = "$(jq -er .compiled_fixture_sha256 "$stock/s4q05-dependency-closure.json")"
lean --version | tee "$out/lean-version.log"
grep -Fq 'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/lean-version.log"
toolbin="$(lean --print-prefix)/bin"
export PATH="$toolbin:$PATH"
test "$(id -u)" -ne 0
test -x /usr/bin/bwrap
test -x "$toolbin/nanoda_bin"
export COMPARATOR_BWRAP=/usr/bin/bwrap
bash "$repo/verification/opica-native-terminal/checker-preflight.sh" "$out/checker-preflight"
sha256sum "$object" "$fixture_object" "$source_file" "$fixture_file" \
  "$stock/replay.json" "$stock/stage-inventory.json" "$stock/dependency-closure.jsonl" \
  "$stock/s4q05-dependency-closure.json" "$stock/s4q05-source.json" > "$out/inputs.sha256"

# This placeholder is confined to the comparator question. The solution
# imports only the real checked proof and the frozen statement.
cat > "$out/HeightChallenge.lean" <<LEAN
import $fixture_module
theorem step4_s4q05_target : $expected := by sorry
LEAN
cat > "$out/HeightSolution.lean" <<LEAN
import $fixture_module
import $source_module
theorem step4_s4q05_target : $expected := @$root
LEAN
cat > "$out/s4q05-comparator.json" <<'JSON'
{
  "challenge_module": "HeightChallenge",
  "solution_module": "HeightSolution",
  "theorem_names": ["step4_s4q05_target"],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "enable_nanoda": true
}
JSON
for module in HeightChallenge HeightSolution; do
  lake env lean -j1 --root="$out" -o "$out/objects/$module.olean" "$out/$module.lean" \
    > "$out/$module.log" 2>&1
done
# Use the pinned comparator's primitives and the exact S4.Q05 wrapper.
targets=(Quot Quot.mk Quot.lift Quot.ind step4_s4q05_target propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk
  Char optParam autoParam semiOutParam outParam)
for module in HeightChallenge HeightSolution; do
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    _ "$out/objects" "$module" -- "${targets[@]}" > "$out/$module.ndjson"
done
lake comparator --config "$out/s4q05-comparator.json" \
  --challenge-from-export="$out/HeightChallenge.ndjson" \
  --solution-from-export="$out/HeightSolution.ndjson" | tee "$out/comparator.log"
for marker in 'Running nanoda kernel on solution' 'nanoda kernel accepts the solution' \
  'Running Lean default kernel on solution' 'Lean default kernel accepts the solution' 'Your solution is okay!'; do
  test "$(grep -Fxc "$marker" "$out/comparator.log")" = 1
done
sha256sum --check --status "$out/inputs.sha256"
sha256sum "$out/HeightChallenge.lean" "$out/HeightSolution.lean" "$out/HeightChallenge.ndjson" \
  "$out/HeightSolution.ndjson" "$out/comparator.log" "$out/s4q05-comparator.json" > "$out/products.sha256"
printf 'S4Q05_EXACT_STOCK_CLOSURE_AND_NANODA_DIAGNOSTIC_PASS\n' > "$out/pass.txt"
