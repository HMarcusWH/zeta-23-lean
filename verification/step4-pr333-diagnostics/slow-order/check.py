"""Compile the two original slow-order contracts against their frozen fixture."""
from pathlib import Path
import json
import os
import subprocess
import sys

SOURCE = os.environ["NATIVE_SOURCE"]
TREE = os.environ["NATIVE_TREE"]
REPO = Path.cwd()
sys.path.insert(0, str(REPO / "verification/step4-pr333"))
import replay_successor as replay
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require

MODULE = "Zeta23.Step4Compression.Native.S5.SlowOrderSchedule"
CANDIDATE = MODULE.replace(".", "/") + ".lean"
FIXTURE = "SlowOrderExpected"
STAGE_FIXTURE = replay.expected_stage_path(FIXTURE)

def run(stage, output, command):
    with output.open("w") as log:
        p = subprocess.run(command, cwd=stage, stdout=log, stderr=subprocess.STDOUT)
    require(p.returncode == 0, output.name + ": " + output.read_text(errors="replace")[-5500:])

def main():
    stage, out = (Path(s).resolve() for s in sys.argv[1:])
    context = json.loads((out / "successor-inputs.json").read_bytes())
    require(replay.revision("HEAD") == SOURCE and replay.revision("HEAD^{tree}") == TREE
            and (context["head"], context["tree"], context["epoch"], context["purpose"], context["scope"])
            == (SOURCE, TREE, "native", "stock", "original"), "wrong source or replay identity")
    files = json.loads((out / "stage-inventory.json").read_bytes())
    require(replay.tracked_inventory(stage) == files, "stage identity mismatch")
    registry = [replay.frozen_json(replay.M39_HEAD, name) for name in (
        "CANDIDATES.json", "RESEARCH_EXTENSION_CONTRACTS.json", "M15_M22_INTAKE.json", "CONTRACTS.json")]
    original, _, defs = replay.select_scope(*registry, "native", "original")
    selected = [r for r in original if r["file"] == CANDIDATE]
    require(len(original) == 70 and len(defs) == 5 and len(selected) == 2 and
            {r["unit_id"] for r in selected} == {"S5.06e", "S5.06f"} and
            all(replay.expected_name(r) == FIXTURE for r in selected), "frozen scope changed")
    freeze = context["expected_type_sources"][FIXTURE]
    require(freeze == replay.SLOW_ORDER_FREEZE and (stage / STAGE_FIXTURE).read_bytes()
            == replay.git("show", freeze + ":" + replay.expected_repo_path(FIXTURE)),
            "frozen statement file differs")
    require((stage / CANDIDATE).read_bytes() == replay.git("show", SOURCE + ":" + CANDIDATE),
            "candidate differs from selected source")
    run(stage, out / "candidate-build.log", ["lake", "build", "+" + MODULE])
    obj = stage / ".lake/build/lib/lean" / Path(STAGE_FIXTURE).with_suffix(".olean")
    obj.parent.mkdir(parents=True,exist_ok=True)
    profile = replay.direct_elaboration_profile("native", (stage / "lakefile.toml").read_bytes())
    require(profile == context["direct_elaboration_resources"], "different Lean budget")
    run(stage, out / "fixture-build.log", ["lake","env","lean",*replay.direct_elaboration_args(STAGE_FIXTURE,profile),
                                            "-o",str(obj),STAGE_FIXTURE])
    evidence = []
    for row in selected:
        unit, root, expected = row["unit_id"], row["root"], row["expected"]
        check = out / (unit + ".lean")
        check.write_text("import Lean\nimport " + replay.module(STAGE_FIXTURE) + "\nimport " + MODULE + "\n"
                         + f"example : {expected} := @{root}\n" + challenge(root, expected)
                         + f"\nset_option pp.universes false\n#print axioms {root}\n")
        log = out / (unit + ".log")
        run(stage, log, ["lake","env","lean",str(check)])
        result = log.read_text()
        axioms = parse_axiom_report(root, result)
        require(axioms is not None and result.count(MARKER) == 1, "rigid type or stock axioms failed for " + unit)
        evidence.append(dict(unit=unit,root=root,expected=expected,axioms=axioms))
    require(replay.tracked_inventory(stage) == files, "tracked stage changed")
    replay.write_json(out / "slow-order-stock.json", dict(source=SOURCE,tree=TREE,wrapper=os.environ["GITHUB_SHA"],
        run_id=os.environ["GITHUB_RUN_ID"],attempt=os.environ["GITHUB_RUN_ATTEMPT"],fixture_freeze=freeze,
        fixture_blob=replay.revision(freeze+":"+replay.expected_repo_path(FIXTURE)),
        candidate_blob=replay.revision(SOURCE+":"+CANDIDATE),roots=evidence,release_accepted=False))

if __name__ == "__main__":
    main()
