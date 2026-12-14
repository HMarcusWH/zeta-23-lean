"""Stock replay of the three relative-completion roots in a prepared compact stage."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report
from replay_successor import direct_elaboration_args, direct_elaboration_profile
from s3_execution import build_module


HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
PACKAGE = "Zeta23Arithmetic.Research.Step4Compression.Continuation"
SOURCE_MODULE = PACKAGE + ".RelativePeriodCompletion"
DATA_MODULE = PACKAGE + ".M50TaggedRatesData"
FIXTURE_MODULE = "Step4PR333Expected.RelativePeriodCompletionExpected"
FIXTURE_NAMESPACE = "Step4PR333Expected.RelativePeriodCompletion"
FIXTURE_FREEZE = "23988269bb14f02d1c371e0d073f545d31c6387b"
FIXTURE_BLOB = "c24fabe6797aba61199cf25fc00b22930e9ee404"
ROOTS = {
    "fixedCompletion_of_relative_span": "Construct",
    "relative_span_of_fixedCompletion": "Recover",
    "taggedSupply_iff_relative_coverage": "Supply",
}


def git(*args):
    return subprocess.check_output(["git", "-C", REPO, *args], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    stage = args.stage.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    receipt = out / "relative-period-stock.json"
    receipt.unlink(missing_ok=True)
    source = Path(*SOURCE_MODULE.split(".")).with_suffix(".lean")
    fixture = HERE / "expected" / "RelativePeriodCompletionExpected.lean"
    head = git("rev-parse", "HEAD")
    git("merge-base", "--is-ancestor", FIXTURE_FREEZE, head)
    fixture_ref = f"{FIXTURE_FREEZE}:{fixture.relative_to(REPO).as_posix()}"
    if git("rev-parse", fixture_ref) != FIXTURE_BLOB or git("ls-tree", FIXTURE_FREEZE, "--", source.as_posix()):
        raise ValueError("Independent relative-period statement freeze differs")
    source_blob = git("rev-parse", f"{head}:{source.as_posix()}")
    if git("hash-object", str(stage / source)) != source_blob:
        raise ValueError("Staged relative-period source differs from the requested commit")
    if (git("rev-parse", f"{head}:{fixture.relative_to(REPO).as_posix()}") != FIXTURE_BLOB
            or git("hash-object", str(fixture)) != FIXTURE_BLOB):
        raise ValueError("Unexpected relative-period statement fixture")

    def run(name, command):
        log = out / f"{name}.log"
        print(name, flush=True)
        with log.open("w", encoding="utf-8") as handle:
            result = subprocess.run(command, cwd=stage, stdout=handle, stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text(encoding="utf-8", errors="replace")[-10000:], file=sys.stderr)
            raise subprocess.CalledProcessError(result.returncode, command)
        return log.read_text(encoding="utf-8", errors="replace")

    # The fixture is elaborated with data declarations before the new theorem bodies.
    build_module(stage, out, DATA_MODULE)
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    def elaborate(name, lean_path):
        obj = stage / ".lake" / "build" / "lib" / "lean" / lean_path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(name, ["lake", "env", "lean", *direct_elaboration_args(lean_path.as_posix(), profile),
                   "-o", obj, lean_path])

    staged_fixture = Path(*FIXTURE_MODULE.split(".")).with_suffix(".lean")
    (stage / staged_fixture).parent.mkdir(parents=True, exist_ok=True)
    (stage / staged_fixture).write_bytes(fixture.read_bytes())
    elaborate("relative-period-expected", staged_fixture)
    # The sole project import of the production module was built above.
    elaborate("relative-period-elaborate", source)

    results = []
    for short, expected in ROOTS.items():
        root = PACKAGE + "." + short
        expected = FIXTURE_NAMESPACE + "." + expected
        probe = out / f"check-{short}.lean"
        probe.write_text(
            f"import Lean\nimport {FIXTURE_MODULE}\nimport {SOURCE_MODULE}\n"
            f"example : {expected} := @{root}\n"
            + challenge(root, expected)
            + f"\nset_option pp.universes false\n#print axioms {root}\n",
            encoding="utf-8",
        )
        report = run(f"relative-period-{short}", ["lake", "env", "lean", probe])
        axioms = parse_axiom_report(root, report)
        if report.count(MARKER) != 1 or axioms is None:
            raise ValueError(f"Failed exact type or axiom challenge for {root}")
        results.append({"root": root, "expected": expected, "axioms": axioms})

    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=stage, text=True)
    receipt.write_text(json.dumps({
        "scope": "relative-period-stock",
        "commit": head,
        "source_blob": source_blob,
        "fixture_blob": FIXTURE_BLOB,
        "fixture_freeze": FIXTURE_FREEZE,
        "compiler": version.strip(),
        "results": results,
        "independent_arithmetic_supplier_admitted": False,
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
