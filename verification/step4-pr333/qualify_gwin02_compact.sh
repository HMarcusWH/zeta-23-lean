#!/usr/bin/env bash
# Shallow diagnostic boundary around the exact original GWIN.02 proof.
set -euo pipefail
if [[ "$#" != 3 ]]; then
  printf 'Usage: %s prepare|alternate STAGE RECEIPT\n' "$0" >&2
  exit 2
fi

base=d9f9d395eb6d2353385aa119096407e3290e10ff
repo=$(git rev-parse --show-toplevel)
stage=$(realpath -m "$2")
stock=$(realpath -m "$3")
[[ "$stock" != "$stage" && "$stock" != "$stage/"* ]]
cd "$repo"
head=$(git rev-parse HEAD)
tree=$(git rev-parse 'HEAD^{tree}')
test "$(git show -s --format=%P HEAD)" = "$base"
test "$head" = "${GITHUB_SHA:-$head}"
test -z "$(git status --porcelain --untracked-files=no)"
diff -u <(printf '%s\n' \
  '.github/workflows/step4-gwin02-qualification.yml' \
  'research/RHRC/graph/FILE_CLASSES.json' \
  'verification/step4-pr333/closure_successor.py' \
  'verification/step4-pr333/qualify_gwin02_compact.sh' \
  'verification/step4-pr333/replay_successor.py' \
  'verification/step4-pr333/test_replay_checks.py') \
  <(git diff --name-only "$base" "$head")
export PYTHONDONTWRITEBYTECODE=1
export STEP4_SUCCESSOR_EXPECTED_FREEZE=ac1f14e833d7067f0b1ebb78a238163023cd94d4
export STEP4_REPLAY_SCOPE=gwin02-root-qualification
export STEP4_REPLAY_PURPOSE=independent-repeat
verifytools="$repo/verification/step4-pr333"

case "$1" in
  prepare)
    mkdir -p "$stock"
    python3 -B "$verifytools/test_replay_checks.py" > "$stock/replay-policy.json"
    python3 -O -B "$verifytools/test_replay_checks.py" > "$stock/replay-policy-optimized.json"
    cmp "$stock/replay-policy.json" "$stock/replay-policy-optimized.json"
    bash "$verifytools/prepare_successor.sh" compact "$stage" "$stock"
    ;;
  alternate)
    cd "$stage"
    out="$stock/gwin02-alternate"
    test ! -e "$out"
    mkdir -p "$out/objects"
    source_module=Zeta23.Step4Compression.Analytic.GWIN.GammaMoments
    source_file=Zeta23/Step4Compression/Analytic/GWIN/GammaMoments.lean
    root=Zeta23.Step4Compression.Analytic.GWIN.gamma_weight_normalization
    fixture_module=Step4PR333Expected.AdditionalWeightedExpected
    fixture_file=Step4PR333Expected/AdditionalWeightedExpected.lean
    expected=Step4PR333Expected.AdditionalWeighted.GWIN02
    object=".lake/build/lib/lean/${source_file%.lean}.olean"
    fixture_object=".lake/build/lib/lean/${fixture_file%.lean}.olean"
    test "$(git hash-object "$source_file")" = 79d76af3b79aae4f65046b4aa0c4af99aac76265
    test "$(git hash-object "$fixture_file")" = 8f975804b0d865efaa3098cc6db5d9ed3e7538b6
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
    PYTHONPATH="$verifytools" python3 -B - "$stock" "$head" "$tree" "$base" "$root" "$expected" \
      "$source_file" "$fixture_file" "$object" "$fixture_object" <<'PY'
import json
import os
import sys
from pathlib import Path

from closure_successor import outputs, sha256
from m36_policy import require
from replay_successor import GWIN02_EXPECTED_ORIGIN, GWIN02_SCOPE, GWIN02_SOURCE_BLOB, tracked_inventory

stock_arg, head, tree, base, root, expected, *file_args = sys.argv[1:]
stock = Path(stock_arg)
source, fixture, obj, fixture_obj = map(Path, file_args)
def load(path):
    return json.loads(path.read_bytes())
manifest = load(Path("lake-manifest.json"))
require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] ==
        ["56a005855ea17e0b0958f73ec801ae140b0a1679"], "wrong compact Mathlib revision")
replay = load(stock / "replay.json")
closure = load(stock / "gwin02-dependency-closure.json")
keys = ("head", "tree", "epoch", "scope", "purpose")
identity = (head, tree, "compact", GWIN02_SCOPE, "independent-repeat")
require(all(tuple(r[k] for k in keys) == identity and r["proof_authority"] is False
            for r in (replay, closure)), "wrong stock or closure receipt")
require(replay["scope_denominator"] == 1 and replay["definition_denominator"] == 0
        and replay["rigid_expected_type"] is True and len(replay["roots"]) == 1,
        "wrong stock diagnostic denominator")
row = replay["roots"][0]
require((row["unit"], row["root"], row["expected_name"], row["expected_source_commit"],
         row["candidate_source_blob"], row["status"]) ==
        ("GWIN.02", root, expected, GWIN02_EXPECTED_ORIGIN, GWIN02_SOURCE_BLOB,
         "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL") and row["candidate_build"] is True
        and row["expected_build"] is True and row["proof_authority"] is False,
        "stock replay did not check the exact proof and frozen proposition")
inventory = stock / "stage-inventory.json"
require(load(inventory) == tracked_inventory(Path.cwd()), "compact source stage has changed")
graph = stock / "dependency-closure.jsonl"
origin = source.with_suffix("").as_posix().replace("/", ".")
check = outputs(graph, [(root, origin)])
require(check["project_declarations"] == [root] and all(closure[k] == v for k, v in check.items()),
        "GWIN.02 project dependency differs")
require((closure["run_id"], closure["run_attempt"], closure["job"]) ==
        tuple(os.environ[k] for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")),
        "closure receipt belongs to a different job attempt")
require((sha256(inventory), sha256(source), sha256(obj)) ==
        (closure["stage_inventory_sha256"], closure["candidate_source_sha256"],
         closure["module_object_sha256"]), "compiled GWIN.02 inputs differ")
record = {
    "source_head": base, "diagnostic_head": head, "diagnostic_tree": tree,
    "unit": "GWIN.02", "root": root, "expected": expected,
    "expected_source_commit": GWIN02_EXPECTED_ORIGIN, "proof_authority": False,
    "compiled_fixture_sha256": sha256(fixture_obj), "fixture_source_sha256": sha256(fixture),
    "dependency_closure_sha256": check["closure_sha256"],
    "run_id": closure["run_id"], "run_attempt": closure["run_attempt"], "job": closure["job"],
}
(stock / "gwin02-alternate/input-lock.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
PY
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
      "$stock/gwin02-dependency-closure.json" "$out/input-lock.json" > "$out/inputs.sha256"

    # This placeholder is confined to the comparator question. The solution
    # imports only the real checked proof and the frozen statement.
    cat > "$out/GammaChallenge.lean" <<LEAN
import $fixture_module
theorem step4_gwin02_target : $expected := by sorry
LEAN
    cat > "$out/GammaSolution.lean" <<LEAN
import $fixture_module
import $source_module
theorem step4_gwin02_target : $expected := @$root
LEAN
    cat > "$out/gwin02-comparator.json" <<'JSON'
{
  "challenge_module": "GammaChallenge",
  "solution_module": "GammaSolution",
  "theorem_names": ["step4_gwin02_target"],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "enable_nanoda": true
}
JSON
    for module in GammaChallenge GammaSolution; do
      lake env lean -j1 --root="$out" -o "$out/objects/$module.olean" "$out/$module.lean" \
        > "$out/$module.log" 2>&1
    done
    # Use the pinned comparator's primitives and the exact GWIN.02 wrapper.
    targets=(Quot Quot.mk Quot.lift Quot.ind step4_gwin02_target propext Classical.choice Quot.sound
      Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
      Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk
      Char optParam autoParam semiOutParam outParam)
    for module in GammaChallenge GammaSolution; do
      lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
        _ "$out/objects" "$module" -- "${targets[@]}" > "$out/$module.ndjson"
    done
    lake comparator --config "$out/gwin02-comparator.json" \
      --challenge-from-export="$out/GammaChallenge.ndjson" \
      --solution-from-export="$out/GammaSolution.ndjson" | tee "$out/comparator.log"
    for marker in 'Running nanoda kernel on solution' 'nanoda kernel accepts the solution' \
      'Running Lean default kernel on solution' 'Lean default kernel accepts the solution' 'Your solution is okay!'; do
      test "$(grep -Fxc "$marker" "$out/comparator.log")" = 1
    done
    sha256sum --check --status "$out/inputs.sha256"
    sha256sum "$out/GammaChallenge.lean" "$out/GammaSolution.lean" "$out/GammaChallenge.ndjson" \
      "$out/GammaSolution.ndjson" "$out/comparator.log" "$out/gwin02-comparator.json" > "$out/products.sha256"
    printf 'GWIN02_EXACT_STOCK_AND_NANODA_DIAGNOSTIC_PASS\n' > "$out/pass.txt"
    ;;
  *)
    printf 'Usage: %s prepare|alternate STAGE RECEIPT\n' "$0" >&2
    exit 2
    ;;
esac
