#!/usr/bin/env bash
# S34S.01 exact-tree diagnostics. This script is not a release or proof admission gate.
set -euo pipefail
base=d9f9d395eb6d2353385aa119096407e3290e10ff
repo=$(git rev-parse --show-toplevel)
stage=$(realpath -m "$2")
receipt=$(realpath -m "$3")
cd "$repo"
head=$(git rev-parse HEAD)
test "$(git show -s --format=%P HEAD)" = "$base"
test "$head" = "${GITHUB_SHA:-$head}"
test -z "$(git status --porcelain --untracked-files=no)"
mkdir -p "$receipt"

case "$1" in
  prepare)
    # The original workflows and original registry must be the base's exact bytes.
    git diff --quiet "$base" HEAD -- .github/workflows/step4-pr333-orchestrate.yml \
      .github/workflows/step4-pr333-canonical.yml verification/step4-pr333/CONTRACTS.json \
      verification/step4-pr333/CANDIDATES.json verification/step4-pr333/expected
    python3 -B verification/step4-pr333/test_replay_checks.py > "$receipt/replay-policy.json"
    python3 -O -B verification/step4-pr333/test_replay_checks.py > "$receipt/replay-policy-optimized.json"
    cmp "$receipt/replay-policy.json" "$receipt/replay-policy-optimized.json"
    bash verification/step4-pr333/prepare_successor.sh generic "$stage" "$receipt"
    ;;
  alternate)
    # The stock rigid challenge and four-channel extractor have already run.
    # Reuse that exact compiled object in a fresh Lean4Lean kernel.
    checker="$(dirname "$stage")/step4-s34slack-lean4lean"
    pin=5518bf83860bab48e8d53f1f447cdd6c50c30c3f
    tree=f6dc8afe8c916c03f89fe94a4ae7150da28f9e37
    batteries=76e1c118b0700b4ceafe99532e887d6431625e1a
    git init -q "$checker"
    git -C "$checker" fetch --depth=1 https://github.com/digama0/lean4lean.git "$pin"
    git -C "$checker" checkout --detach FETCH_HEAD
    test "$(git -C "$checker" rev-parse HEAD)" = "$pin"
    test "$(git -C "$checker" rev-parse 'HEAD^{tree}')" = "$tree"
    cmp "$checker/lean-toolchain" "$stage/lean-toolchain"
    python3 -B - "$batteries" "$checker/lake-manifest.json" "$stage/lake-manifest.json" <<'PY'
import json, sys
from pathlib import Path
for path in sys.argv[2:]:
    manifest = json.loads(Path(path).read_bytes())
    if [p["rev"] for p in manifest["packages"] if p["name"] == "batteries"] != [sys.argv[1]]:
        raise SystemExit(f"Pinned Batteries identity differs in {path}")
PY
    (
      cd "$checker"
      lake build +Lean4Lean.Replay
    ) > "$receipt/lean4lean-build.log" 2>&1 || { tail -100 "$receipt/lean4lean-build.log"; exit 1; }
    cd "$stage"
    module=Zeta23Arithmetic/Research/Step4Compression/S34Slack/RelaxedScaleBalance
    test "$(git hash-object "$module.lean")" = aefb82ae18d5029a88c520a98fe2c89100c63d53
    test "$(git hash-object Step4PR333Expected/GenericExpected.lean)" = d63725a1a10837e135730afea8114617d4bb8767
    printf '%s\n' "$pin" "$tree" "$batteries" > "$receipt/lean4lean-pins.txt"
    sha256sum "$module.lean" ".lake/build/lib/lean/$module.olean" \
      Step4PR333Expected/GenericExpected.lean ".lake/build/lib/lean/Step4PR333Expected/GenericExpected.olean" \
      > "$receipt/lean4lean-inputs.sha256"
    python3 -B - "$head" "$(git -C "$repo" rev-parse 'HEAD^{tree}')" "$receipt" <<'PY'
import json, os, sys
from pathlib import Path
head, tree, out = sys.argv[1:]
out = Path(out)
receipt = json.loads((out / "s34s01-dependency-closure.json").read_bytes())
replay = json.loads((out / "replay.json").read_bytes())
hashes = [line.split()[0] for line in (out / "lean4lean-inputs.sha256").read_text().splitlines()]
keys = ("head", "tree", "scope", "purpose", "epoch")
identity = (head, tree, "s34slack-root-qualification", "independent-repeat", "generic")
root = "Zeta23Arithmetic.Research.Step4Compression.S34Slack.remainder_bound_of_power_slack_budget"
root_map = [(r["unit"], r["root"], r["status"], r["expected_name"]) for r in replay["roots"]]
if (tuple(receipt[k] for k in keys) != identity or tuple(replay[k] for k in keys) != identity
        or receipt["run_id"] != os.environ["GITHUB_RUN_ID"]
        or receipt["run_attempt"] != os.environ["GITHUB_RUN_ATTEMPT"]
        or hashes[:2] != [receipt["candidate_source_sha256"], receipt["module_object_sha256"]]
        or root_map != [("S34S.01", root, "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL", "Step4PR333Expected.Generic.S34S01")]
        or [r["name"] for r in receipt["roots"]] != [root] or receipt["proof_authority"] is not False):
    raise SystemExit("S34S.01 Lean4Lean inputs differ from the exact stock and closure receipts")
PY
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --run "$2"' _ \
      "$checker/.lake/build/lib/lean" "$repo/verification/step4-pr333/s34slack_alternate.lean" \
      | tee "$receipt/lean4lean-s34s01.log"
    test "$(grep -c '^S34S01_FRESH_ALTERNATE_PASS [1-9][0-9]* replayed declarations$' "$receipt/lean4lean-s34s01.log")" = 1
    sha256sum --check --status "$receipt/lean4lean-inputs.sha256"
    ;;
  *)
    printf 'Usage: %s prepare|alternate STAGE RECEIPT\n' "$0" >&2
    exit 2
    ;;
esac
