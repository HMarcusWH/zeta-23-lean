"""Supplemental exact S3 covariance/family checks; stock evidence only.

Use a fresh stage from qualify_s3_direct.sh prepare. The physical covariance
statement has a separate pre-change freeze. Family checks reuse the original
expanded fixture, including a definitional check of the existing target.
"""
import argparse
import json
import re
import subprocess
from pathlib import Path

from closure_successor import sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from qualify_shared import toolchain
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from s3_execution import S3, build_module, git, identity, run, save

COVARIANCE_FREEZE = "92e8db3ddde9b1368395a4011213285b7ea5a628"
FAMILY_FREEZE = "2a2fefd7b0aa678ae66842423dddef92f5ccf104"
EXPECTED = "Step4PR333Expected."
SPECS = {
    "covariance": {
        "freeze": COVARIANCE_FREEZE,
        "fixture": "S3SourceCovarianceExpected",
        "expected": EXPECTED + "S3SourceCovariance.Covariance",
        "module": S3 + "SourceMatch",
        "roots": [S3 + "data_projected_covariance"],
    },
    "families": {
        "freeze": FAMILY_FREEZE,
        "fixture": "S3DirectCompletionExpected",
        "expected": EXPECTED + "S3DirectCompletion.Family",
        "module": S3 + "IndependentSupplier",
        "roots": [
            S3 + "exists_family_covolumeSq_le_via_projected_coverage_direct",
            S3 + "exists_family_covolumeSq_le_via_projected_coverage",
            S3 + "exists_family_covolumeSq_le_via_projected_coverage_isotypic",
        ],
    },
}


def with_objects(objects, *args):
    return ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
            "_", str(objects), *args]


def qualify(group, stage, receipt, out):
    require(out != stage and stage not in out.parents, "evidence must be outside stage")
    require(not out.exists(), "supplemental evidence directory already exists")
    out.mkdir(parents=True)
    spec = SPECS[group]
    original = json.loads((receipt / "s3-source.json").read_bytes())
    current = identity()
    require(original == {**current, "sources": tracked_inventory(stage)},
            "stage differs from its exact S3 source receipt")
    require(not any((stage / ".lake/build").rglob("*.olean")), "inherited project objects")

    path = "verification/step4-pr333/expected/" + spec["fixture"] + ".lean"
    git("merge-base", "--is-ancestor", spec["freeze"], "HEAD")
    expected = git("show", spec["freeze"] + ":" + path)
    require(expected == git("show", "HEAD:" + path), "supplemental fixture changed after freeze")
    version = toolchain(stage, out)

    # Reuse the existing dependency-cone builder on real source files. The
    # temporary module contains imports only and is removed before the seal check.
    imports = {spec["module"]}
    imports.update(re.findall(r"^import ([\w.]+)$", expected.decode(), re.M))
    aggregate = "Zeta23Arithmetic.Research.Step4Compression.Continuation.S3SourceJoinQualificationImports"
    driver = stage / (aggregate.replace(".", "/") + ".lean")
    require(not driver.exists(), "reserved import module already exists")
    driver.write_text("".join("import " + module + "\n" for module in sorted(imports)))
    try:
        build_module(stage, out, aggregate)
    finally:
        driver.unlink()

    # Keep supplemental expectations outside the sealed stage; no old fixture
    # or existing target is overwritten.
    fmod = EXPECTED + spec["fixture"]
    fpath = Path(fmod.replace(".", "/") + ".lean")
    src = out / "source"
    fixture = src / fpath
    fixture.parent.mkdir(parents=True)
    fixture.write_bytes(expected)
    objects = out / "objects"
    obj = objects / fpath.with_suffix(".olean")
    obj.parent.mkdir(parents=True)
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    run(stage, out, "fixture", ["lake", "env", "lean",
        *direct_elaboration_args(fpath.as_posix(), profile), "--root=" + str(src),
        "-o", str(obj), str(fixture)])

    imports = "import Lean\nimport " + fmod + "\nimport " + spec["module"] + "\n"
    probes = []
    if group == "families":
        probes.append("example : " + S3 +
            "exists_family_covolumeSq_le_via_projected_coverage_direct_target = " +
            spec["expected"] + " := rfl\n")
    for root in spec["roots"]:
        probes.append("example : " + spec["expected"] + " := @" + root + "\n" +
                      challenge(root, spec["expected"]) + "\n#print axioms " + root + "\n")
    positive = out / "Positive.lean"
    positive.write_text(imports + "\n".join(probes))
    positive_log = run(stage, out, "rigid-and-axioms",
                       with_objects(objects, str(positive)))
    text = positive_log.read_text()
    axioms = {root: parse_axiom_report(root, text) for root in spec["roots"]}
    require(text.count(MARKER) == len(spec["roots"]) and
            all(report is not None for report in axioms.values()), "incomplete positive comparison")

    # An ordinary receiving endpoint admits this changed implication, but a
    # rigid comparison must reject it. Import errors do not pass the control.
    negative = out / "Negative.lean"
    altered = "Step4S3SourceJoinControl.Conditional"
    negative.write_text(imports + "def " + altered + " : Prop := True → " +
        spec["expected"] + "\nexample : " + altered + " := fun _ => @" +
        spec["roots"][0] + "\n" + challenge(spec["roots"][0], altered))
    negative_log = out / "negative-control.log"
    with negative_log.open("wb") as stream:
        result = subprocess.run(with_objects(objects, str(negative)), cwd=stage,
                                stdout=stream, stderr=subprocess.STDOUT)
    ntext = negative_log.read_text(errors="replace")
    require(result.returncode != 0 and "M27 exact elaborated type mismatch" in ntext
            and MARKER not in ntext, "rigid negative control did not reject the changed statement")

    require(original == {**identity(), "sources": tracked_inventory(stage)},
            "source changed during supplemental checking")
    save(out / "supplemental-stock.json", {
        **current, "group": group, "fixture_freeze": spec["freeze"],
        "fixture_blob": git("rev-parse", spec["freeze"] + ":" + path).decode().strip(),
        "fixture_sha256": sha256(fixture), "compiler": version,
        "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
        "roots": spec["roots"], "axioms": axioms,
        "module_olean_sha256": sha256(stage / ".lake/build/lib/lean" /
                                      (spec["module"].replace(".", "/") + ".olean")),
        "fixture_olean_sha256": sha256(obj),
        "positive_log_sha256": sha256(positive_log),
        "negative_log_sha256": sha256(negative_log),
        "negative_exit_code": result.returncode,
        "status": "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL",
        "dependency_closure": "PENDING", "independent_repeat": "PENDING",
        "alternate_kernel": "PENDING", "proof_authority": False,
        "canonical_admission": False,
    })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=SPECS)
    parser.add_argument("stage", type=Path)
    parser.add_argument("source_receipt", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    qualify(args.group, args.stage.resolve(), args.source_receipt.resolve(), args.out.resolve())
