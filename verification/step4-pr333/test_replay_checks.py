"""Exercise the rigid-type and exact-root axiom checks without the research corpus."""

import argparse
import hashlib
import json
import pathlib
import subprocess

import replay_successor as replay
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report
from replay_successor import LITERAL_PREIMAGE_SOURCE, LITERAL_PREIMAGE_BLOB, REPAIR_PREFLIGHTS, RESEARCH_INTAKES, matches_m34_namespace_qualification, matches_reviewed_fixture_notation, permitted_source, select_real_exponent_successor, select_scope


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


def test_reviewed_fixture_notation():
    owner = "M34-ACTUAL-ARCHIVE"
    fixture = "M34ActualArchiveExpected"
    original = "  (hm : 1≤m) (hmr : m≤r)\n".encode()
    repaired = "  (hm : 1 ≤ m) (hmr : m≤r)\n".encode()
    require(matches_reviewed_fixture_notation(owner, fixture, original, repaired), "M34 binder spacing")
    rejected = [
        (owner, fixture, original, repaired.replace(b"1", b"0")),
        (owner, fixture, original, repaired.replace("1 ≤ m".encode(), b"1 < m")),
        (owner, fixture, original, repaired.replace("m≤r".encode(), "r≤m".encode())),
        (owner, fixture, original, repaired + b" "),
        (owner, fixture, original + original, repaired + original),
        (owner, fixture, original, original),
        ("M28-SOURCE", fixture, original, repaired),
        (owner, "M28Expected", original, repaired),
    ]
    for case in rejected:
        require(not matches_reviewed_fixture_notation(*case), "unexpected fixture edit accepted")
    return len(rejected) + 1


def test_m49_inner_product_scope():
    owner = "M49-FIXED-HEIGHT"
    fixture = "M49FixedHeightExpected"
    before = b"open scoped Matrix ComplexOrder BigOperators\n"
    after = b"open scoped Matrix ComplexOrder BigOperators InnerProductSpace\n"
    statement = "def PairingIntegral : Prop := ∀ j x v, ‖j ⟪x, v⟫_ℂ‖ ≤ 1\n".encode()
    original = before + statement
    repaired = after + statement
    require(matches_reviewed_fixture_notation(owner, fixture, original, repaired),
            "M49 exact notation scope")
    rejected = [
        (owner, fixture, original, original),
        (owner, fixture, original, repaired.replace(b"1", b"2")),
        (owner, fixture, original, repaired.replace("≤".encode(), "<".encode())),
        (owner, fixture, original, repaired.replace(b"InnerProductSpace", b"Fint")),
        (owner, fixture, original, repaired + b"\n"),
        (owner, fixture, original + before, repaired + before),
        ("M34-ACTUAL-ARCHIVE", fixture, original, repaired),
        (owner, "M49OtherExpected", original, repaired),
    ]
    for case in rejected:
        require(not matches_reviewed_fixture_notation(*case), "unreviewed M49 fixture edit")
    return len(rejected) + 1


def test_m34_namespace_qualification():
    prefix = b"open ComplexInnerProductSpace Fintype Gf "
    before = prefix + b"GeneralLinearGroup Matrix Module NumberField\n  Parameters Space Valued WeilData WithZero\n"
    after = prefix + b"Matrix.GeneralLinearGroup Matrix Module NumberField\n  Parameters Space Valued WeilData WithZero\n"
    binder = "def VacuumHasSum : Prop := ∀ (m : ℕ) (hm : 1 ≤ m), True\n".encode()
    require(matches_m34_namespace_qualification(before + binder, after + binder), "M34 qualified matrix namespace")
    rejected = [
        (before, before), (before, after.replace(b"Matrix.", b"LinearMap.")),
        (before + binder, after + binder.replace(b"1", b"0")),
        (before + binder, after + binder.replace("1 ≤ m".encode(), "1≤m".encode())),
        (before, after.replace(b"Valued ", b"")), (before + before, after + before),
    ]
    for original, candidate in rejected:
        require(not matches_m34_namespace_qualification(original, candidate), "undocumented M34 fixture change")
    return len(rejected) + 1


def test_scope_denominators(directory):
    def read(name):
        return json.loads((directory / f"{name}.json").read_text(encoding="utf-8"))

    candidates = read("CANDIDATES")
    extension = read("RESEARCH_EXTENSION_CONTRACTS")
    intake = read("M15_M22_INTAKE")
    registry = read("CONTRACTS")
    expected = (
        ("compact", "continuation-m34-actual-archive-attributed", 10, 0),
        ("compact", "continuation-m35-actual-physical-attributed", 5, 0),
        ("compact", "continuation-m43-orbit-matrix", 3, 0),
        ("compact", "continuation-m35-actual-orbit-average-attributed", 4, 0),
        ("compact", "continuation-m35-physical-blocks-receiver-attributed", 1, 0),
        ("compact", "continuation-m43-actual-isotypic-attributed", 4, 0),
        ("compact", "continuation-m33-vacuum-source-attributed", 7, 0),
        ("compact", "continuation-m33-actual-chain-attributed", 7, 0),
        ("compact", "continuation-st28-actual-height-attributed", 2, 0),
        ("generic", "continuation-m34-word-assembly", 7, 0),
        ("generic", "continuation-m35-finite-orbit-average", 5, 0),
        ("compact", "continuation-m34-saturation-core", 4, 0),
        ("compact", "continuation-m48-retained-short-attributed", 3, 0),
        ("compact", "continuation-m48-attributed-short-source", 3, 0),
        ("compact", "continuation-m48-fixed-prefix-bridge", 2, 0),
        ("compact", "continuation-m49-remaining-receivers-attributed", 4, 0),
        ("generic", "continuation-m28-scalar", 4, 0),
        ("compact", "continuation-m28-paid-source-attributed", 5, 0),
        ("compact", "continuation-m47-physical-covariance-attributed", 12, 0),
        ("compact", "continuation-m49-attributed-handoff-source", 6, 0),
        ("compact", "continuation-m50-attributed-handoff-source", 2, 0),
        ("compact", "continuation-m51-m50-handoff-attributed", 3, 0),
        ("compact", "continuation-m51-polar-attributed", 3, 0),
        ("compact", "gwin02-root-qualification", 1, 0),
        ("generic", "s34slack-root-qualification", 1, 0),
        ("compact", "continuation-m35-block-trace", 9, 0),
        ("compact", "continuation-m43-basis-evaluation", 1, 0),
        ("compact", "continuation-m43-common-basis", 4, 0),
        ("compact", "continuation-m43-eigencopy-grouping", 7, 0),
        ("compact", "continuation-m43-finite-coordinates", 17, 0),
        ("compact", "continuation-m50-population-attributed", 5, 0),
        ("compact", "continuation-m50-tagged-selector-attributed", 15, 0),
        ("compact", "continuation-m50-wide-rebase-attributed", 5, 0),
        ("compact", "continuation-m34-smith-word-attributed", 8, 0),
        ("compact", "continuation-m33-ordered-triangle-attributed", 3, 0),
        ("compact", "continuation-m34-local-letters-attributed", 7, 0),
        ("compact", "continuation-m35-metric-core-attributed", 7, 0),
        ("compact", "continuation-m42-actual-trace-attributed", 3, 0),
        ("compact", "continuation-m42-m35-petersson-attributed", 1, 0),
        ("compact", "continuation-m42-m47-actual-frame-attributed", 6, 0),
        ("compact", "continuation-m42-m47-direct-s3-attributed", 13, 0),
        ("compact", "continuation-m48-actual-prefix", 1, 0),
        ("compact", "continuation-m48-m49-tagged-handoff", 14, 0),
        ("compact", "continuation-m49-fixed-height", 16, 0),
        ("compact", "continuation-m53-actual-completion", 3, 0),
        ("compact", "continuation-m53-tagged-handoff", 4, 0),
        ("compact", "continuation-m54-actual-scales", 4, 0),
        ("compact", "continuation-m54-sharp-handoff", 5, 0),
        ("compact", "continuation-m54-sharp-period", 1, 0),
        ("compact", "continuation-m55-end-period-attributed", 2, 0),
        ("compact", "continuation-m55-full-actual-attributed", 17, 0),
        ("generic", "continuation-rh2-continuum-center", 1, 0),
        ("generic", "continuation-rh2-rational-centering", 3, 0),
        ("generic", "continuation-st28-height-root", 1, 0),
        ("generic", "continuation-st31-weyl-denominator", 2, 0),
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
    scope = "gwin02-root-qualification"
    roots, _, _ = select_scope(candidates, extension, intake, registry, "compact", scope)
    require(roots == [r for r in candidates["units"] if r["unit_id"] == "GWIN.02"],
            "GWIN.02 diagnostic must reuse the exact registered root")
    wrong_fixture = {**candidates, "units": [
        ({**r, "expected": "Step4PR333Expected.GammaOriginal.GWIN01"}
         if r["unit_id"] == "GWIN.02" else r) for r in candidates["units"]
    ]}
    rejected(wrong_fixture, intake, registry, "compact", scope, "GWIN.02 frozen candidate differs")
    optional_contract = {**registry, "units": [
        ({**u, "support_release_required": False}
         if u["unit_id"] == "GWIN.02" else u) for u in registry["units"]
    ]}
    rejected(candidates, intake, optional_contract, "compact", scope, "mandatory frozen support proof")
    rejected(candidates, intake, registry, "calibration", scope, "unsupported")
    scope = "s34slack-root-qualification"
    roots, _, _ = select_scope(candidates, extension, intake, registry, "generic", scope)
    require(roots == [r for r in candidates["units"] if r["unit_id"] == "S34S.01"],
            "S34S.01 diagnostic must reuse the exact registered root")
    wrong_fixture = {**candidates, "units": [
        ({**r, "expected": "Step4PR333Expected.Generic.S34P07"} if r["unit_id"] == "S34S.01" else r)
        for r in candidates["units"]
    ]}
    rejected(wrong_fixture, intake, registry, "generic", scope, "S34S.01 frozen candidate differs")
    optional_contract = {**registry, "units": [
        ({**r, "support_release_required": False} if r["unit_id"] == "S34S.01" else r)
        for r in registry["units"]
    ]}
    rejected(candidates, intake, optional_contract, "generic", scope, "mandatory frozen support proof")
    rejected(candidates, intake, registry, "compact", scope, "unsupported")
    return len(expected) + 12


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
    actual_scope = "continuation-m42-m47-actual-frame-attributed"
    for name in ("M42FillingTrace", "M47ActualRowRank", "M47RowPosTargets"):
        require(permitted_source(prefix + name + ".lean", "compact", actual_scope, intake),
                f"missing actual-frame source {name}")
        require(not permitted_source(prefix + name + ".lean", "compact", "original", intake),
                f"actual-frame source leaked into original scope {name}")
    for name in ("M42FrameCharge", "M42TraceTests", "M42TraceMean", "M47FrameRank"):
        require(permitted_source(prefix + name + ".lean", "compact", actual_scope, intake),
                f"missing exact actual-frame provider {name}")
    require(not permitted_source(retained, "compact", actual_scope, intake),
            "actual frame requires an authenticated donor")
    require(permitted_source(retained, "compact", actual_scope, intake, (retained,)),
            "approved actual-frame donor")
    require(not permitted_source(prefix + "M47HilbertCoordinates.lean", "compact", actual_scope, intake),
            "unrelated coordinate scope leaked into actual-frame scope")
    data_scope = "continuation-m42-actual-trace-attributed"
    direct_scope = "continuation-m42-m47-direct-s3-attributed"
    trace = prefix + "M42ActualTrace.lean"
    require(permitted_source(trace, "compact", data_scope, intake), "actual trace replay source")
    require(permitted_source(trace, "compact", direct_scope, intake), "one-way trace dependency")
    require(not permitted_source(trace, "compact", actual_scope, intake), "trace leaked to frame scope")
    for name in ("M42SpectralHalf", "M47DirectSpectral", "M47DirectEnough"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", direct_scope, intake), f"missing direct receiver {name}")
        require(not permitted_source(path, "compact", data_scope, intake), f"downstream receiver leaked {name}")
    for scope in (data_scope, direct_scope):
        for name in ("M24DyadGeometry", "M24SourceRankTransport"):
            path = prefix + name + ".lean"
            require(not permitted_source(path, "compact", scope, intake), f"unauthenticated donor {name}")
            require(permitted_source(path, "compact", scope, intake, (path,)), f"authenticated donor {name}")
    m55_scope = "continuation-m55-end-period-attributed"
    m55_candidate = prefix + "M55EndPeriodSet.lean"
    m55_shared = prefix + "M55FiniteEvaluationCore.lean"
    require(permitted_source(m55_candidate, "compact", m55_scope, intake), "M55 actual source rejected")
    require(permitted_source(m55_shared, "compact", m55_scope, intake), "M55 generic prerequisite rejected")
    require(not permitted_source(m55_candidate, "generic", "continuation-m55-finite", intake),
            "M55 attributed source leaked into the generic scope")
    require(not permitted_source(retained, "compact", m55_scope, intake, (retained,)),
            "Unrelated retained source leaked into the M55 scope")
    m55_full_scope = "continuation-m55-full-actual-attributed"
    require(permitted_source(m55_candidate, "compact", m55_full_scope, intake),
            "M55 full trace rejected the retained end-period result")
    require(permitted_source(m55_shared, "compact", m55_full_scope, intake),
            "M55 full trace rejected the generic evaluation result")
    require(permitted_source(prefix + "M54DualPriceCore.lean", "compact", m55_full_scope, intake),
            "M55 full trace rejected the generic dual price result")
    m55_trace = prefix + "M55UniversalEndTrace.lean"
    require(permitted_source(m55_trace, "compact", m55_full_scope, intake), "M55 full trace source rejected")
    require(not permitted_source(m55_trace, "compact", m55_scope, intake),
            "M55 full trace leaked into the end-period diagnostic")
    require(not permitted_source(m55_trace, "compact", "original", intake),
            "M55 full trace leaked into the original scope")
    retained = prefix + "M25ScalePrice.lean"
    scope = "continuation-m49-fixed-height"
    require(not permitted_source(retained, "compact", scope, intake), "M49 requires an authenticated retained source")
    require(permitted_source(retained, "compact", scope, intake, (retained,)), "approved M49 retained source")
    require(not permitted_source(retained, "compact", "original", intake, (retained,)), "M49 core leaked into original")
    m53_scope = "continuation-m53-actual-completion"
    for name in ("M49FixedCompletion", "M49FixedCompletionData", "M49HeightReceipts", "M53PeriodCore"):
        shared = prefix + name + ".lean"
        require(permitted_source(shared, "compact", m53_scope, intake), f"M53 shared module {name}")
    for name in ("M53PriceCore", "M42FrameCharge"):
        require(not permitted_source(prefix + name + ".lean", "compact", m53_scope, intake),
                f"unrelated candidate leaked into M53: {name}")
    require(not permitted_source(prefix + "M53ActualPeriodComplement.lean", "compact", "original", intake),
            "M53 actual source must stay in its attributed scope")
    require(not permitted_source(retained, "compact", m53_scope, intake),
            "M53 requires an authenticated scale-price source")
    require(permitted_source(retained, "compact", m53_scope, intake, (retained,)),
            "approved M53 retained scale-price source")
    tagged_scope = "continuation-m48-m49-tagged-handoff"
    for name in ("M48TaggedBasis", "M48TaggedBasisData", "M49Budget",
                 "M49FixedCompletion", "M49FixedCompletionData", "M49HeightReceipts"):
        require(permitted_source(prefix + name + ".lean", "compact", tagged_scope, intake),
                f"tagged handoff shared source {name}")
    for name in ("M47TraceRank", "M42FrameCharge", "M24AttributedShortNormalization"):
        require(not permitted_source(prefix + name + ".lean", "compact", tagged_scope, intake),
                f"unrelated source leaked into tagged handoff: {name}")
    for other_scope in ("original", "continuation-m49-fixed-height", "continuation-m48-tagged"):
        require(not permitted_source(prefix + "M49TaggedCore.lean", "compact", other_scope, intake),
                f"tagged handoff source leaked into {other_scope}")
    require(not permitted_source(retained, "compact", tagged_scope, intake),
            "tagged handoff requires the authenticated scale-price source")
    require(permitted_source(retained, "compact", tagged_scope, intake, (retained,)),
            "approved tagged handoff scale-price source")
    handoff_scope = "continuation-m53-tagged-handoff"
    shared_handoff = (
        "M48ShortWitnessData",
        "M48StrongPrefixData",
        "M48TaggedBasisData",
        "M49Budget",
        "M49FixedCompletion",
        "M49FixedCompletionData",
        "M49HeightReceipts",
        "M49HeightScale",
        "M49TaggedCore",
        "M49TaggedReceiptData",
        "M53ActualPeriodComplement",
        "M53EmptyCompletion",
        "M53PeriodCore",
        "M53PriceCore",
    )
    for name in shared_handoff:
        require(permitted_source(prefix + name + ".lean", "compact", handoff_scope, intake),
                f"M53 handoff shared source {name}")
    for name in ("M48ShortWitness", "M48StrongPrefix", "M47TraceRank", "M24AttributedShortNormalization"):
        require(not permitted_source(prefix + name + ".lean", "compact", handoff_scope, intake),
                f"unrelated source leaked into M53 handoff: {name}")
    for other_scope in ("original", "continuation-m53-actual-completion", "continuation-m48-m49-tagged-handoff"):
        require(not permitted_source(prefix + "M53Handoff.lean", "compact", other_scope, intake),
                f"M53 handoff source leaked into {other_scope}")
    require(not permitted_source(retained, "compact", handoff_scope, intake),
            "M53 handoff requires the authenticated scale-price source")
    require(permitted_source(retained, "compact", handoff_scope, intake, (retained,)),
            "approved M53 handoff scale-price source")
    m54_scope = "continuation-m54-actual-scales"
    for name in ("M49FixedCompletion", "M49FixedCompletionData", "M53PriceCore", "M54DualPriceCore"):
        require(permitted_source(prefix + name + ".lean", "compact", m54_scope, intake),
                f"M54 shared module {name}")
    require(not permitted_source(prefix + "M54ActualScales.lean", "compact", "original", intake),
            "M54 actual source must stay in its attributed scope")
    for name in ("M49HeightReceipts", "M53PeriodCore", "M42FrameCharge"):
        require(not permitted_source(prefix + name + ".lean", "compact", m54_scope, intake),
                f"unrelated candidate leaked into M54: {name}")
    require(not permitted_source(retained, "compact", m54_scope, intake, (retained,)),
            "M54 first-scale scope must not claim a retained scale-price exception")
    m54_sharp_scope = "continuation-m54-sharp-period"
    for name in ('M49FixedCompletion', 'M49FixedCompletionData', 'M53PeriodCore', 'M53PriceCore', 'M54DualPriceCore', 'M54ActualScales'):
        require(permitted_source(prefix + name + ".lean", "compact", m54_sharp_scope, intake),
                f"M54 sharp shared module {name}")
    require(not permitted_source(prefix + "M54ActualPeriodSelfTest.lean", "compact", "original", intake),
            "M54 sharp source requires its attributed diagnostic scope")
    for name in ("M49HeightReceipts", "M42FrameCharge"):
        require(not permitted_source(prefix + name + ".lean", "compact", m54_sharp_scope, intake),
                f"M54 period scope excludes unrelated completion proof {name}")
    m54_sharp_scope = "continuation-m54-sharp-handoff"
    for name in ('M49FixedCompletion', 'M49FixedCompletionData', 'M53PeriodCore', 'M53PriceCore', 'M54DualPriceCore', 'M54ActualScales', 'M49HeightReceipts', 'M53EmptyCompletion', 'M54ActualPeriodSelfTest'):
        require(permitted_source(prefix + name + ".lean", "compact", m54_sharp_scope, intake),
                f"M54 sharp shared module {name}")
    require(not permitted_source(prefix + "M54SharpHandoff.lean", "compact", "original", intake),
            "M54 sharp source requires its attributed diagnostic scope")
    for name in ("M25ScalePrice", "M25SchurPrice"):
        source = prefix + name + ".lean"
        require(not permitted_source(source, "compact", m54_sharp_scope, intake),
                f"M54 requires exact retained source for {name}")
        require(permitted_source(source, "compact", m54_sharp_scope, intake, (source,)),
                f"M54 approved retained source {name}")
    actual_prefix = "continuation-m48-actual-prefix"
    providers = (
        "M42ActualTrace",
        "M42FillingTrace",
        "M42FrameCharge",
        "M42TraceMean",
        "M42TraceTests",
        "M47ActualRowRank",
        "M47DirectEnough",
        "M47FrameRank",
        "M47TraceRank",
        "M48ShortWitness",
        "M48ShortWitnessData",
        "M48StrongPrefix",
        "M48StrongPrefixData",
        "M48TaggedBasis",
        "M48TaggedBasisData",
    )
    for name in providers:
        require(permitted_source(prefix + name + ".lean", "compact", actual_prefix, intake),
                f"missing exact M48 actual-prefix provider {name}")
    for name in ("M47DirectSpectral", "M49TaggedCore", "M24AttributedShortNormalization"):
        require(not permitted_source(prefix + name + ".lean", "compact", actual_prefix, intake),
                f"unrelated source leaked into actual-prefix scope: {name}")
    for other in ("original", "continuation-m48-m49-tagged-handoff", "continuation-m42-m47-direct-s3-attributed"):
        require(not permitted_source(prefix + "M48ActualPrefix.lean", "compact", other, intake),
                f"actual-prefix source leaked into {other}")
    for name in ("M24DyadGeometry", "M24SourceRankTransport"):
        path = prefix + name + ".lean"
        require(not permitted_source(path, "compact", actual_prefix, intake),
                f"actual-prefix source needs its exact donor pin: {name}")
        require(permitted_source(path, "compact", actual_prefix, intake, (path,)),
                f"missing authenticated actual-prefix donor {name}")
    retained_attributed = prefix + "M24AttributedShortNormalization.lean"
    attributed_short = "continuation-m48-attributed-short-source"
    require(permitted_source(retained_attributed, "compact", attributed_short, intake, (retained_attributed,)),
            "the attributed M48 adapter lost its exact retained normalization")
    require(not permitted_source(retained_attributed, "compact", attributed_short, intake),
            "the M48 adapter requires an authenticated donor")
    require(not permitted_source(retained_attributed, "generic", attributed_short, intake, (retained_attributed,)),
            "the retained normalization donor requires the compact epoch")
    for other in (actual_prefix, "continuation-m48-retained-short-attributed", "continuation-m48-fixed-prefix-bridge"):
        require(not permitted_source(retained_attributed, "compact", other, intake, (retained_attributed,)),
                f"the attributed normalization donor leaked into {other}")
    petersson_scope = "continuation-m42-m35-petersson-attributed"
    for name in ("M35PeterssonReceipt", "M42M35Bridge"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", petersson_scope, intake), f"missing bridge source {name}")
        require(not permitted_source(path, "compact", direct_scope, intake), f"Petersson bridge leaked {name}")
    require(permitted_source(prefix + "M42SpectralHalf.lean", "compact", petersson_scope, intake),
            "missing exact prior half-spectrum receipt")
    require(not permitted_source(prefix + "M47DirectSpectral.lean", "compact", petersson_scope, intake),
            "unrelated M47 receiver leaked into Petersson scope")
    path = prefix + "M24SourceRankTransport.lean"
    require(not permitted_source(path, "compact", petersson_scope, intake), "unauthenticated ramification donor")
    require(permitted_source(path, "compact", petersson_scope, intake, (path,)), "authenticated ramification donor")
    triangle_scope = "continuation-m33-ordered-triangle-attributed"
    for name in ("M33TriangleOrderedDefs", "M33TriangleOrdered"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", triangle_scope, intake), f"missing M33 triangle source {name}")
        require(not permitted_source(path, "compact", "original", intake), f"M33 triangle leaked {name}")
    require(not permitted_source(prefix + "M35InvariantSplit.lean", "compact", triangle_scope, intake),
            "unrelated isotypic geometry in first-arrow triangle scope")
    metric_scope = "continuation-m35-metric-core-attributed"
    for name in ("M35MetricCoreDefs", "M35MetricCore"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", metric_scope, intake), f"missing M35 conditional metric {name}")
        require(not permitted_source(path, "compact", "original", intake), f"M35 metric leaked {name}")
    require(permitted_source(prefix + "M33TriangleOrderedDefs.lean", "compact", metric_scope, intake),
            "missing exact M33 ordered Gram definition")
    require(not permitted_source(prefix + "M33TriangleOrdered.lean", "compact", metric_scope, intake),
            "M33 ordered triangle proofs leaked into M35 metric scope")
    local_letters_scope = "continuation-m34-local-letters-attributed"
    for name in ("M34LocalLettersDefs", "M34LocalLetters"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", local_letters_scope, intake),
                f"missing M34 local alphabet source {name}")
        require(not permitted_source(path, "compact", "original", intake), f"M34 local alphabet leaked {name}")
    for name in ("M33M34WalkWordsDefs", "M33WalkMajorant", "M34WordCode"):
        require(permitted_source(prefix + name + ".lean", "compact", local_letters_scope, intake),
                f"missing exact prior word normalization provider {name}")
    require(not permitted_source(prefix + "M35MetricCore.lean", "compact", local_letters_scope, intake),
            "unrelated M35 metric proofs leaked into M34 local alphabet")
    smith_word_scope = "continuation-m34-smith-word-attributed"
    for name in ("M34SmithWordDefs", "M34SmithWord"):
        path = prefix + name + ".lean"
        require(permitted_source(path, "compact", smith_word_scope, intake),
                f"missing M34 Smith-word source {name}")
        require(not permitted_source(path, "compact", local_letters_scope, intake),
                f"Smith-word source leaked into local alphabet {name}")
    for name in ("M33M34WalkWordsDefs", "M33WalkMajorant", "M34WordCode", "M34LocalLettersDefs", "M34LocalLetters"):
        require(permitted_source(prefix + name + ".lean", "compact", smith_word_scope, intake),
                f"missing exact Smith-word provider {name}")
    require(not permitted_source(prefix + "M35MetricCore.lean", "compact", smith_word_scope, intake),
            "unrelated M35 metric proofs leaked into M34 Smith word")
    original_fixture = (directory / "expected/M34LocalLettersExpected.lean").read_text(encoding="utf-8")
    compact_fixture = (directory / "expected/M34LocalLettersCompactExpected.lean").read_text(encoding="utf-8")
    opening = "open Zeta23Arithmetic.Research.Step4Compression.Continuation\n"
    require(original_fixture.count(opening) == 1, "M34 historical fixture scope changed")
    require(compact_fixture == original_fixture.replace(
        opening, opening + "\nattribute [local instance] m34ResidueFintype\n"),
        "M34 compact fixture changed the frozen seven propositions")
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
    retained_definition = prefix + "M26RebaseDefinitions.lean"
    for layer in ("wide-rebase", "tagged-selector", "population"):
        scope = f"continuation-m50-{layer}-attributed"
        require(not permitted_source(retained_definition, "compact", scope, intake),
                "M50 rebase definitions require their exact retained pin")
        require(permitted_source(retained_definition, "compact", scope, intake, (retained_definition,)),
                "M50 permitted definition-only module is missing")
        unrelated = prefix + "M26AttributedComposition.lean"
        require(not permitted_source(unrelated, "compact", scope, intake, (unrelated,)),
                "M26 attributed composition leaked into an M50 core slice")
    require(not permitted_source(retained_definition, "compact", "original", intake, (retained_definition,)),
            "M50 definition-only module leaked into original")
    return len(cases) + 239


def test_round19_repair_bindings(directory):
    prefix = "Zeta23Arithmetic/Research/Step4Compression/Continuation/"
    expected = {
        "M47DirectSpectral.lean": ("f282205c0eee9ef762385cf11f848b991660909a", 1),
        "M25AggregateComposition.lean": ("6ce0bbe0591e195b73a9750201231e66035833ec", 3),
        "M49FixedCompletion.lean": ("5a6c0c6ba7cde82eb1d1be0f31f9a1fbc59102e3", 1),
        "M49HeightReceipts.lean": ("cc90a6e835b08acf2e19116155cd63c0cdc56c9d", 1),
        "M49QuotientReceipt.lean": ("160301889920adffc47bfa6f3bcf861c9742967f", 1),
        "M26StrongResidual.lean": ("622cf4d75026d18241279e8eeee6946145d0c228", 4),
        "M24AttributedShortNormalization.lean": ("dca2d9e3bfb50b01266852e2562c8dfc00f9c47d", 3),
        "M48ActualPrefix.lean": ("2af2a15b16d81234e5446d9d85ee33d7ef6c1262", 1),
        "M35PhysicalBlocks.lean": ("dc82d3c96b9fece0c46f76ab77e33d37ee59dad3", 1),
        "M43ActualBlocks.lean": ("b82b07aabe3967c9cb45dd84cb27614fe4e363ca", 1),
        "M50Population.lean": ("739da316cfad247c785018c9bb8e16fac9daf2f2", 1),
    }
    repo = directory.resolve().parent.parent

    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])

    def blob(data):
        return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

    for name, (digest, count) in expected.items():
        path = prefix + name
        bindings = [
            record[key][path]
            for record in RESEARCH_INTAKES.values()
            for key in ("source_blobs", "retained_core_blobs")
            if path in record.get(key, {})
        ]
        require(bindings == [digest] * count, f"Round 19 exact active binding differs: {name}")
        data = (repo / path).read_bytes()
        if name == "M50Population.lean":
            head = git("rev-parse", "HEAD").decode().strip()
            transition = replay.authenticate_intake_source(head, path, digest, "M50-POPULATION")
            if transition is not None:
                original = git("show", f"{transition['predecessor']}:{path}")
                require(blob(original) == digest, "Round 19 historical M50 population bytes differ")
                require(blob(data) == transition["effective_blob"], "Reviewed R3 M50 population bytes differ")
                continue
        require(blob(data) == digest, f"Round 19 reviewed source differs: {name}")
    fixture = "verification/step4-pr333/expected/M49FixedHeightExpected.lean"
    require(blob((repo / fixture).read_bytes()) == "7b3e8413383be1972218c881845a1cdb2cd62750",
            "Round 19 must retain the independent M49 fixture")
    require(RESEARCH_INTAKES["continuation-m49-fixed-height"]["expected_notation_scope_repair"]["freeze"]
            == "985644eaa40452f62d7bfdb056057c1baa328309", "M49 fixture provenance differs")
    for scope, name in (
        ("continuation-m42-m47-direct-s3-attributed", "M47DirectSpectral"),
        ("continuation-m28-paid-source-attributed", "M25AggregateComposition"),
        ("continuation-m49-fixed-height", "M49FixedCompletion"),
        ("continuation-m49-fixed-height", "M49HeightReceipts"),
        ("continuation-m49-remaining-receivers-attributed", "M49QuotientReceipt"),
        ("continuation-intake-core", "M26StrongResidual"),
        ("continuation-intake-attributed", "M24AttributedShortNormalization"),
        ("continuation-m48-actual-prefix", "M48ActualPrefix"),
        ("continuation-m35-physical-blocks-receiver-attributed", "M35PhysicalBlocks"),
        ("continuation-m43-actual-isotypic-attributed", "M43ActualBlocks"),
        ("continuation-m50-population-attributed", "M50Population"),
    ):
        require("Continuation/" + name + ".lean" in REPAIR_PREFLIGHTS[scope],
                f"Round 19 missing repair preflight: {name}")
    return 2 * len(expected) + 2 + 11


def test_receiver_and_clearing_intakes(directory):
    import tempfile
    from unittest.mock import patch

    def rejects(message, check, *args):
        try:
            check(*args)
        except ValueError as err:
            require(message in str(err), str(err))
        else:
            raise ValueError("mutation accepted: " + message)

    head = replay.revision("HEAD")
    receiver = replay.M35_RECEIVER
    owner = replay.RESEARCH_SOURCE_SCOPES[receiver]
    shared = "continuation-m43-actual-isotypic-attributed"
    require(receiver in replay.RESEARCH_SHARED_SOURCES[shared]
            and owner == "continuation-m35-physical-blocks-receiver-attributed", "M43 receiver provider")
    m35 = RESEARCH_INTAKES[owner]
    m55 = RESEARCH_INTAKES[replay.M55_FULL_SCOPE]
    transitions = {}
    for record, count in ((m35, 1), (m55, 17)):
        require(len(record["roots"]) == count and replay.authenticate_research_intake(
            head, record, transitions) == record["expected_freeze"], "changed research denominator or fixture")
        rejects("original expected-source blob differs", replay.authenticate_research_intake, head,
                {**record, "expected_blob": "0" * 40})
    require(transitions[receiver]["historical_blob"] == replay.M35_RECEIVER_ORIGINAL
            and transitions[receiver]["intermediate_blob"] == replay.M35_RECEIVER_R3
            and transitions[receiver]["effective_blob"] == replay.M35_RECEIVER_CAST, "M35 cast history")
    require(transitions[replay.M55_INVARIANTS]["helper_blobs"] == replay.M55_CLEARING
            and len(replay.M55_CLEARING) == 2, "clearing helper inventory")
    rejects("cast repair ancestry", replay.authenticate_m35_receiver, replay.M35_CAST_PARENT,
            replay.M35_RECEIVER_CAST)
    rejects("cast repair binding", replay.authenticate_m35_receiver, head, replay.M35_RECEIVER_R3)
    rejects("inventory differs", replay.authenticate_m55_invariants, head, replay.M55_INVARIANTS_ORIGINAL)
    with patch.object(replay, "M55_DONOR", replay.M55_INTEGRATION):
        rejects("exact clearing donor differs", replay.authenticate_m55_invariants, head,
                replay.M55_INVARIANTS_EXPLICIT)
    intake = json.loads((directory / "M24_M26_INTAKE.json").read_bytes())
    for path in replay.M55_CLEARING:
        admitted = {key for key in replay.ROOT_COUNTS if permitted_source(path, *key, intake)}
        require(admitted == {("compact", replay.M55_FULL_SCOPE)}, "clearing helper scope leak")
    with tempfile.TemporaryDirectory() as tmp:
        stage = pathlib.Path(tmp)
        files = [receiver, *replay.M55_CLEARING, replay.M55_INVARIANTS]
        for path in files:
            replay.materialize(replay.git("show", f"{head}:{path}"), stage / path)
        replay.verify_transition_stage(head, stage, transitions)
        for path in files:
            original = (stage / path).read_bytes()
            if path == replay.M55_INVARIANTS:
                altered = original.replace(b".M55ExplicitClearing\n", b".M55ClearingArithmetic\n")
            else:
                altered = original + b"\n"
            (stage / path).write_bytes(altered)
            rejects("source: " + path, replay.verify_transition_stage, head, stage, transitions)
            (stage / path).write_bytes(original)
    return 18


def test_round20_literal_preimage(directory):
    repo = directory.resolve().parent.parent
    path = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24LiteralDataPreimage.lean"
    data = (repo / path).read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
    require(LITERAL_PREIMAGE_SOURCE == path and LITERAL_PREIMAGE_BLOB == "ab7e1ce8ba9bffbf27c5837a88b2e2bc8eb00405",
            "Round 20 literal preimage binding differs")
    require(digest == LITERAL_PREIMAGE_BLOB, "Round 20 reviewed literal preimage differs")
    require("Continuation/M24LiteralDataPreimage.lean" in REPAIR_PREFLIGHTS["continuation-intake-core"],
            "Round 20 literal preimage preflight missing")
    return 3


def test_compact_arithmetic_prerequisites(directory):
    import tomllib
    compact = (directory / "s4q-review-20261209/evidence/source-stage/lakefile.toml").read_bytes()
    host = (directory.resolve().parents[1] / "lakefile.toml").read_bytes()
    lake = tomllib.loads(compact.decode())
    library, = [lib for lib in lake["lean_lib"] if lib["name"] == "Zeta23Arithmetic"]
    require(library["leanOptions"] == {
        "autoImplicit": False, "relaxedAutoImplicit": False, "maxSynthPendingDepth": 3,
        "maxHeartbeats": 4000000, "pp": {"unicode": {"fun": True}},
    } and lake["moreLeanArgs"] == ["--tstack=400000"], "compact arithmetic Lake options")
    profile = replay.direct_elaboration_profile("compact", compact)
    base = ["--tstack=400000", "-DmaxHeartbeats=4000000"]
    retained = [*base, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]
    package = ["--tstack=400000", "-DmaxHeartbeats=800000"]
    right = "Zeta23Arithmetic/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean"
    cases = (
        (right, retained), ("Zeta23Arithmetic/New/Exchange/CrudeRows.lean", retained),
        ("Zeta23Arithmetic/NativePrincipal.lean", retained), ("Zeta23Arithmetic.lean", retained),
        ("Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean", base),
        ("Zeta23Arithmetic/Library/Unrelated.lean", base),
        ("Zeta23/Step4Compression/Weighted/S2/PowerControls.lean", package),
        ("R3DirectExpected/RowPositive.lean", package),
    )
    for path, expected in cases:
        require(replay.direct_elaboration_args(path, profile) == expected, "direct options differ for " + path)
    for epoch, raw, expected in (("calibration", compact, base), ("native", host, ["-DmaxHeartbeats=800000"]),
                                 ("generic", host, ["-DmaxHeartbeats=800000"])):
        other = replay.direct_elaboration_profile(epoch, raw)
        require(replay.direct_elaboration_args(right, other) == expected, "options escaped into " + epoch)
    try:
        replay.direct_elaboration_profile("compact", compact.replace(b"maxSynthPendingDepth = 3", b"maxSynthPendingDepth = 4"))
    except ValueError as err:
        require("unexpected replay Lake configuration" in str(err), str(err))
    else:
        raise ValueError("accepted changed arithmetic Lake configuration")
    return len(cases) + 5


def test_attributed_m22_budget(directory):
    import tempfile
    repo = directory.resolve().parents[1]
    path = replay.M22_ATTRIBUTED_SOURCE
    original = (repo / path).read_bytes()
    intake = json.loads((directory / "M15_M22_INTAKE.json").read_bytes())
    require(hashlib.sha1(f"blob {len(original)}\0".encode() + original).hexdigest() ==
            intake["file_blobs"][path], "M22 source differs from the intake")
    compact = (directory / "s4q-review-20261209/evidence/source-stage/lakefile.toml").read_bytes()
    host = (repo / "lakefile.toml").read_bytes()
    scopes = {"continuation-attributed", "continuation-intake-attributed",
              "continuation-m49-attributed-handoff-source", "continuation-m50-attributed-handoff-source"}
    require(scopes == replay.M22_ATTRIBUTED_SCOPES, "unexpected M22 scopes")
    for scope in sorted(scopes):
        profile = replay.replay_elaboration_profile("compact", scope, compact)
        require(replay.replay_module_args(path, profile, repo) ==
                ["--tstack=400000", "-DmaxHeartbeats=16000000"], "M22 finite module budget")
    for epoch, scope, lake in (("compact", "original", compact), ("compact", "continuation", compact),
                               ("calibration", "original", compact), ("native", "original", host),
                               ("generic", "original", host)):
        require(replay.replay_elaboration_profile(epoch, scope, lake) ==
                replay.direct_elaboration_profile(epoch, lake), "unrelated scope resource drift")
    require(replay.replay_module_args(path.replace("M22AttributedGeneratorRefactor", "M22DefectCompletionCandidate"),
                                      profile, repo) == ["--tstack=400000", "-DmaxHeartbeats=4000000"],
            "M22 override escaped the intended module")
    require(replay.replay_module_args("Step4PR333Expected/ContinuationCompletionExpected.lean", profile, repo) ==
            ["--tstack=400000", "-DmaxHeartbeats=800000"], "fixture resource drift")
    with tempfile.TemporaryDirectory() as tmp:
        stage = pathlib.Path(tmp)
        (stage / path).parent.mkdir(parents=True)
        (stage / path).write_bytes(original + b"\n")
        altered = {**profile, "attributed_m22": {**profile["attributed_m22"], "args": ["-DmaxHeartbeats=0"]}}
        for bad_profile, root in ((profile, stage), (altered, repo)):
            try:
                replay.replay_module_args(path, bad_profile, root)
            except ValueError as err:
                require("attributed M22" in str(err), str(err))
            else:
                raise ValueError("accepted altered M22 source or resource setting")
    return 15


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
        "fixture_notation_checks": test_reviewed_fixture_notation(),
        "m34_namespace_checks": test_m34_namespace_qualification(),
        "m49_inner_product_scope_checks": test_m49_inner_product_scope(),
        "round19_repair_binding_checks": test_round19_repair_bindings(args.registry_dir),
        "receiver_and_clearing_checks": test_receiver_and_clearing_intakes(args.registry_dir),
        "round20_literal_preimage_checks": test_round20_literal_preimage(args.registry_dir),
        "compact_arithmetic_prerequisite_checks": test_compact_arithmetic_prerequisites(args.registry_dir),
        "attributed_m22_budget_checks": test_attributed_m22_budget(args.registry_dir),
        "scope_checks": test_scope_denominators(args.registry_dir),
        "research_scope_import_checks": test_research_scope_imports(args.registry_dir),
        "versioned_contract_checks": test_versioned_contract_selection(args.registry_dir),
        "stock_lean_checks": test_stock_lean(args.lean) if args.lean else 0,
        "proof_authority": False,
    }, sort_keys=True))
