"""Exercise the rigid-type and exact-root axiom checks without the research corpus."""

import argparse
import json
import pathlib
import subprocess

from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report
from replay_successor import permitted_source, select_real_exponent_successor, select_scope


ROOT = "ReplayFixture.root"
REPORT = f"'{ROOT}'"
OTHER_REPORT = "'ReplayFixture.other' does not depend on any axioms\n"
POSITIVE_FIXTURE = """import Lean

namespace ReplayFixture

def expected.{u} : Prop := ∀ α : Type u, α → True
theorem root.{u} : ∀ α : Type u, α → True := fun _ _ => True.intro

def expectedClassical.{u} : Prop := ∀ α : Type u, Nonempty α → Nonempty α
theorem classical.{u} : ∀ α : Type u, Nonempty α → Nonempty α :=
  fun _ h => ⟨Classical.choice h⟩

axiom untrusted : True
def expectedTrust : Prop := True
theorem outsideAllowlist : True := untrusted

end ReplayFixture
"""


def require(condition, label):
    if not condition:
        raise ValueError(label)


def test_reports():
    cases = (
        (f"{REPORT} does not depend on any axioms\n", []),
        (
            f"{REPORT} depends on axioms: [propext,\r\n Classical.choice.{{u}}, Quot.sound.{{u_1}}]\r\n",
            ["Classical.choice", "Quot.sound", "propext"],
        ),
        (OTHER_REPORT + f"{REPORT} depends on axioms: [Quot.sound]\n", ["Quot.sound"]),
        (OTHER_REPORT, None),
        (f"'{ROOT}Suffix' does not depend on any axioms\n", None),
        (OTHER_REPORT + f"{REPORT} depends on axioms: [ReplayFixture.untrusted]\n", None),
        (f"{REPORT} depends on axioms: [sorryAx]\n" + OTHER_REPORT, None),
        (f"{REPORT} depends on axioms: [propext,\n" + OTHER_REPORT, None),
        (f"{REPORT} depends on axioms: [propext]\n{REPORT} does not depend on any axioms\n", None),
        (f"{REPORT} depends on axioms: [Classical.choice, Classical.choice.{{u}}]\n", None),
        (f"{REPORT} depends on axioms: [Quot.sound.{{u}}.extra]\n", None),
        (f"{REPORT} depends on axioms: [propext] extra text\n", None),
    )
    for report, expected in cases:
        require(parse_axiom_report(ROOT, report) == expected, repr(report))
    require(challenge(ROOT, "ReplayFixture.expected").count(MARKER) == 1, "unique marker")
    return len(cases) + 1


def test_scope_denominators(directory):
    def read(name):
        return json.loads((directory / f"{name}.json").read_text(encoding="utf-8"))

    candidates = read("CANDIDATES")
    extension = read("RESEARCH_EXTENSION_CONTRACTS")
    intake = read("M15_M22_INTAKE")
    registry = read("CONTRACTS")
    expected = (
        ("compact", "continuation-m35-block-trace", 9, 0),
        ("compact", "continuation-m43-basis-evaluation", 1, 0),
        ("compact", "continuation-m43-common-basis", 4, 0),
        ("compact", "continuation-m43-finite-coordinates", 17, 0),
        ("compact", "continuation-m43-eigencopy-grouping", 7, 0),
        ("compact", "continuation-m42-spectral-trace", 7, 0),
        ("generic", "continuation-m42-m47-trace", 6, 0),
        ("generic", "continuation-m55-finite-class-count", 1, 0),
        ("compact", "continuation-m42-normalized-trace-attributed", 1, 0),
        ("generic", "continuation-m47-frame", 3, 0),
        ("generic", "continuation-m48-tagged", 2, 0),
        ("generic", "continuation-m50-scalar", 3, 0),
        ("generic", "continuation-m53-m54-core", 17, 0),
        ("generic", "continuation-m55-finite", 12, 0),
        ("generic", "continuation-st27-retained", 3, 0),
        ("native", "continuation-st2-st3-sawtooth", 2, 0),
        ("native", "continuation-st2-st3-floor", 2, 0),
        ("generic", "continuation-m30-metric", 4, 0),
        ("generic", "continuation-m31-occupation", 6, 0),
        ("generic", "continuation-m32-vacuum", 7, 0),
        ("generic", "continuation-m47-coordinates", 3, 0),
        ("generic", "continuation-m33-m35-core", 10, 0),
        ("generic", "continuation-m33-m34-words", 17, 0),
        ("generic", "continuation-m35-invariant", 6, 0),
        ("generic", "original", 42, 0),
        ("native", "original", 70, 5),
        ("native", "source-joins", 2, 0),
        ("compact", "original", 56, 22),
        ("calibration", "original", 1, 0),
        ("generic", "continuation", 11, 0),
        ("generic", "continuation-m42-frame", 1, 0),
        ("generic", "continuation-m49", 2, 0),
        ("generic", "continuation-m51-gamma", 2, 0),
        ("compact", "continuation", 12, 0),
        ("compact", "continuation-attributed", 2, 0),
        ("compact", "continuation-intake-core", 46, 0),
        ("compact", "continuation-intake-attributed", 10, 0),
        ("compact", "continuation-intake-population", 3, 0),
    )
    for epoch, scope, root_count, definition_count in expected:
        roots, fragments, definitions = select_scope(candidates, extension, intake, registry, epoch, scope)
        require((len(roots), len(fragments), len(definitions)) == (root_count, 0, definition_count),
                f"unexpected denominators for {epoch}/{scope}")

    def rejected(candidates, intake, registry, epoch, scope, message):
        try:
            select_scope(candidates, extension, intake, registry, epoch, scope)
        except ValueError as exc:
            require(message in str(exc), str(exc))
        else:
            raise ValueError(f"{epoch}/{scope} accepted invalid data")

    rejected(candidates, intake, registry, "native", "continuation-attributed", "unsupported")
    bad_candidates = {**candidates, "units": [
        *candidates["units"], next(r for r in candidates["units"] if r["epoch"] == "generic"),
    ]}
    rejected(bad_candidates, intake, registry, "generic", "original", "root denominator")
    stale_intake = {**intake, "compile_only_fragments": [
        *intake["compile_only_fragments"], {"root": "Unreviewed.fragment"},
    ]}
    rejected(candidates, stale_intake, registry, "compact", "continuation", "unupgraded fragment")
    bad_registry = {**registry, "units": [
        u for u in registry["units"] if u["implementation_status"] != "TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED"
    ]}
    rejected(candidates, intake, bad_registry, "compact", "original", "definition denominator")
    return len(expected) + 4


def run_lean(lean, source):
    return subprocess.run(
        [lean, "--stdin"],
        input=source,
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
        timeout=120,
    )


def test_versioned_contract_selection(directory):
    def read(name):
        return json.loads((directory / f"{name}.json").read_text(encoding="utf-8"))

    registry = read("CONTRACTS")
    record = read("S504D_REAL_CONTRACT")
    roots, fragments, definitions = select_scope(
        read("CANDIDATES"), read("RESEARCH_EXTENSION_CONTRACTS"), read("M15_M22_INTAKE"),
        registry, "native", "original",
    )
    active = select_real_exponent_successor(roots, registry, record)
    changed = [(before, after) for before, after in zip(roots, active, strict=True) if before != after]
    require(len(active) == 70 and not fragments and len(definitions) == 5, "versioned native denominators")
    require(len(changed) == 1, "S5.04d successor must replace exactly one root")
    original, replacement = changed[0]
    require(original["root"] == record["legacy"]["root"] and original["expected"] == record["legacy"]["expected"],
            "legacy S5.04d identity")
    require(replacement["root"] == record["root"] and replacement["expected"] == record["expected"]
            and replacement["contract_version"] == record["contract_version"]
            and replacement["proof_authority"] is False, "active S5.04d identity")
    require(next(r for r in active if r.get("unit_id") == "S5.04d::j1-log") ==
            next(r for r in roots if r.get("unit_id") == "S5.04d::j1-log"), "independent first-order contract")
    bad_records = (
        {**record, "expected": record["legacy"]["expected"]},
        {**record, "root": roots[0]["root"]},
        {**record, "legacy": {**record["legacy"], "planned_file": next(iter(record["source_blobs"]))}},
    )
    for bad in bad_records:
        try:
            select_real_exponent_successor(roots, registry, bad)
        except ValueError:
            continue
        raise ValueError("invalid S5.04d versioned contract accepted")
    return 5 + len(bad_records)


def test_research_scope_imports(directory):
    intake = json.loads((directory / "M24_M26_INTAKE.json").read_text(encoding="utf-8"))
    prefix = "Zeta23Arithmetic/Research/Step4Compression/Continuation/"
    cases = (
        ("M42FrameCharge.lean", "continuation-m42-frame", True),
        ("M42FrameCharge.lean", "continuation-m42-spectral-trace", True),
        ("M42LowCount.lean", "continuation-m42-spectral-trace", True),
        ("M42LowCount.lean", "continuation-m42-frame", False),
        ("M47TraceRank.lean", "continuation-m42-spectral-trace", False),
        ("M42FrameCharge.lean", "continuation-m47-frame", True),
        ("M42FrameCharge.lean", "continuation-m48-tagged", False),
        ("M47FrameRank.lean", "continuation-m42-frame", False),
        ("M47FrameRank.lean", "continuation-m47-frame", True),
    )
    for source, scope, allowed in cases:
        require(permitted_source(prefix + source, "generic", scope, intake) == allowed,
                f"unexpected research import permission for {source} in {scope}")
    retained = prefix + "M24DyadGeometry.lean"
    scope = "continuation-m42-normalized-trace-attributed"
    require(not permitted_source(retained, "compact", scope, intake), "M42 requires an authenticated retained source")
    require(permitted_source(retained, "compact", scope, intake, (retained,)), "approved M42 retained source")
    require(not permitted_source(retained, "compact", "original", intake, (retained,)), "M42 core leaked into original")
    m43_scope = "continuation-m43-eigencopy-grouping"
    for name in ("M43EigenGroupingDefs.lean", "M43EigenCopies.lean", "M43Intertwiners.lean", "M43Grouping.lean"):
        require(permitted_source(prefix + name, "compact", m43_scope, intake), f"missing M43 source {name}")
        require(not permitted_source(prefix + name, "compact", "original", intake), f"M43 source leaked {name}")
    require(permitted_source(prefix + "M35InvariantSplit.lean", "compact", m43_scope, intake),
            "missing M43 invariant splitting provider")
    require(not permitted_source(prefix + "M42LowCount.lean", "compact", m43_scope, intake),
            "unrelated M42 proof leaked into M43 groupings")
    coordinate_scope = "continuation-m43-finite-coordinates"
    for name in ("M43CoordinateDefs.lean", "M43Coordinates.lean"):
        require(permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"missing M43 coordinates {name}")
        require(not permitted_source(prefix + name, "compact", m43_scope, intake),
                f"M43 coordinates leaked into splitting {name}")
    for name in ("M35InvariantSplit.lean", "M43EigenGroupingDefs.lean"):
        require(permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"missing coordinate definition provider {name}")
    for name in ("M43EigenCopies.lean", "M43Intertwiners.lean", "M43Grouping.lean"):
        require(not permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"unrelated grouping proof leaked into coordinates {name}")
    basis_scope = "continuation-m43-common-basis"
    for name in ("M43CommonBasisDefs.lean", "M43CommonBasisCore.lean", ):
        require(permitted_source(prefix + name, "compact", basis_scope, intake),
                f"missing M43 basis {name}")
        require(not permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"M43 basis leaked into coordinates {name}")
    for name in ("M35InvariantSplit.lean", "M43EigenGroupingDefs.lean", ):
        require(permitted_source(prefix + name, "compact", basis_scope, intake),
                f"missing basis provider {name}")
    require(not permitted_source(prefix + "M43Grouping.lean", "compact", basis_scope, intake),
            "M43 grouping proof leaked into the basis assembly")
    basis_scope = "continuation-m43-basis-evaluation"
    for name in ("M43CommonBasis.lean", ):
        require(permitted_source(prefix + name, "compact", basis_scope, intake),
                f"missing M43 basis {name}")
        require(not permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"M43 basis leaked into coordinates {name}")
    for name in ("M35InvariantSplit.lean", "M43EigenGroupingDefs.lean", "M43CommonBasisDefs.lean", "M43CommonBasisCore.lean", ):
        require(permitted_source(prefix + name, "compact", basis_scope, intake),
                f"missing basis provider {name}")
    require(not permitted_source(prefix + "M43Grouping.lean", "compact", basis_scope, intake),
            "M43 grouping proof leaked into the basis assembly")
    trace_scope = "continuation-m35-block-trace"
    for name in ("M35IsotypicReceiverDefs.lean", "M35BlockTrace.lean", "M35IsotypicReceiverCore.lean", ):
        require(permitted_source(prefix + name, "compact", trace_scope, intake),
                f"missing M35 finite trace {name}")
        require(not permitted_source(prefix + name, "compact", coordinate_scope, intake),
                f"M35 finite trace leaked into coordinates {name}")
    require(permitted_source("Zeta23Arithmetic/Research/Step4Compression/S3/ProjectionDefinitions.lean", "compact", trace_scope, intake),
            "missing exact projection definition provider")
    require(not permitted_source(prefix + "M43CommonBasis.lean", "compact", trace_scope, intake),
            "unrelated common basis proof leaked into M35 finite trace")
    return len(cases) + 44


def test_stock_lean(lean):
    accepted = (
        (ROOT, "ReplayFixture.expected", []),
        ("ReplayFixture.classical", "ReplayFixture.expectedClassical", ["Classical.choice"]),
        ("ReplayFixture.outsideAllowlist", "ReplayFixture.expectedTrust", None),
    )
    positive = POSITIVE_FIXTURE + "".join(
        f"example : {expected} := @{root}\n"
        + challenge(root, expected)
        + f"set_option pp.universes false\n#print axioms {root}\n"
        for root, expected, _ in accepted
    )
    done = run_lean(lean, positive)
    require(done.returncode == 0, done.stdout)
    require(done.stdout.count(MARKER) == len(accepted), done.stdout)
    require("'ReplayFixture.outsideAllowlist' depends on axioms:" in done.stdout, done.stdout)
    for root, _, axioms in accepted:
        require(parse_axiom_report(root, done.stdout) == axioms, done.stdout)

    negative = POSITIVE_FIXTURE + """namespace ReplayFixture
def wrongType.{u} : Prop := ∀ α : Type u, α → False
def wrongArity : Prop := ∀ α : Type, α → True
end ReplayFixture
example : ReplayFixture.wrongArity := @ReplayFixture.root
""" + challenge(ROOT, "ReplayFixture.wrongType") + challenge(ROOT, "ReplayFixture.wrongArity")
    done = run_lean(lean, negative)
    require(done.returncode != 0, done.stdout)
    require(MARKER not in done.stdout, done.stdout)
    require("M27 exact elaborated type mismatch" in done.stdout, done.stdout)
    require("M27 rigid universe arity mismatch" in done.stdout, done.stdout)
    return len(accepted) + 2


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", help="path to a pinned Lean executable for the smoke checks")
    cli.add_argument("--registry-dir", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent)
    args = cli.parse_args()
    print(json.dumps({
        "status": "PASS",
        "parser_and_generator_checks": test_reports(),
        "scope_checks": test_scope_denominators(args.registry_dir),
        "research_scope_import_checks": test_research_scope_imports(args.registry_dir),
        "versioned_contract_checks": test_versioned_contract_selection(args.registry_dir),
        "stock_lean_checks": test_stock_lean(args.lean) if args.lean else 0,
        "proof_authority": False,
    }, sort_keys=True))
