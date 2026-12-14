#!/usr/bin/env python3
"""Final-source geometry checks, separate from the preserved historical overlays.

`generic` checks the canonical nine generic roots and three compatibility APIs
twice using the preserved portable verifier. `stock` checks one exact geometry
or arithmetic support scope on a fresh, authenticated compact stage. `alternate`
consumes a successful stock receipt and runs the unchanged sandbox/comparator.
No command admits an original unit, independent supplier, or scientific claim.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
REL = "verification/step4-pr333/integration-20261209/geometry/"
HELPERS = "verification/step4-pr333/"
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PROJECT = ("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")
S34 = "Zeta23Arithmetic.Research.Step4Compression.S34."
CONT = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
S4Q = "Zeta23Arithmetic.Research.Step4Compression.S4Q."
S34_JOIN = {
    "unit_id": "S34.08",
    "root": S34 + "joint_short_completion_receipt",
    "module": S34 + "JointCoverageCompletion",
    "advertised_target": S34 + "joint_short_completion_receipt_target",
    "fixture": REL + "expected/S34SourceJoinExpected.lean",
    "fixture_module": "Step4PR333IntegrationExpected.S34SourceJoinExpected",
    "expected": "Step4PR333IntegrationExpected.S34SourceJoin.",
}
FROZEN_HELPERS = {
    "Step4Closure.lean": "da60be30a33363cf6d116c7e1dcf50b91a337ce4",
    "closure_successor.py": "660fdd83f6673883c2fc8c7831f2084ad2bbd853",
    "intake_successor.py": "8ea706a61322051ea0aed725df20e862716cda11",
    "intake_gate.py": "e738732a20f9ed531155f09082520ddc26e30fe2",
    "m36_policy.py": "b64ded2ba1b3d9295cef33c1347ba12256b1f3e5",
}
SCOPES = {
    "scalar": {
        "fixture": HELPERS + "expected/JointBudgetReceiversExpected.lean",
        "fixture_module": "Step4PR333Expected.JointBudgetReceiversExpected",
        "fixture_namespace": "Step4PR333Expected.JointBudgetReceivers.",
        "freeze": "5793b631385bc572190119453e1bfef29d4703e1",
        "fixture_blob": "c13e87fac41ef576df235bab754c906253cab30b",
        "frozen_candidates": {
            "Zeta23Arithmetic/Research/Step4Compression/S34/JointBudgetReceivers.lean":
                "ff474133b3bb5353178a3df870ba49bc24754b33",
        },
        "provenance": "PRESERVED_INDEPENDENT_5793b631_FIXTURE_WITH_1ac0305b_SCALAR_REPAIR",
        "rows": [
            (S34 + "joint_defect_quotient_budgets_of_common_price", S34 + "JointBudgetReceivers", "CommonPrice"),
            (S34 + "joint_quotient_budget_of_rank_cap", S34 + "JointBudgetReceivers", "QuotientRankCap"),
            (S34 + "joint_budget_equivalence_of_price_eq", S34 + "JointBudgetReceivers", "PriceEquality"),
            (S34 + "joint_budgets_of_common_index_cap", S34 + "JointBudgetReceivers", "IndexCap"),
            (S34 + "joint_remainder_bound_of_common_height", S34 + "JointBudgetReceivers", "Remainder"),
        ],
    },
    "common-prefix": {
        "fixture": HELPERS + "expected/CommonPrefixQuotientExpected.lean",
        "fixture_module": "Step4PR333Expected.CommonPrefixQuotientExpected",
        "fixture_namespace": "Step4PR333Expected.CommonPrefixQuotient.",
        "freeze": "853493979792613cf2985664b76de3a96502e52c",
        "fixture_blob": "3f83d8c14f0041434e5b29a9efc6034c554bd599",
        "frozen_dependencies": {
            "Zeta23Arithmetic/Research/Step4Compression/S4Q/CommonPrefixQuotientData.lean":
                "d18f14f93b4cbc35df767428d08f2b11cd4a665b",
        },
        "provenance": "PRESERVED_INDEPENDENT_85349397_FIXTURE_WITH_EXTERNAL_PERIOD_FIT_AND_PREFIX",
        "rows": [
            (S4Q + "fixed_prefix_receipt_of_relative_span", S4Q + "CommonPrefixQuotientReceipt", "Fixed"),
            (S4Q + "common_prefix_receipts_of_relative_spans", S4Q + "CommonPrefixQuotientReceipt", "Common"),
            (S4Q + "trace_common_prefix_quotient_receipts", S4Q + "TraceCommonPrefixQuotientReceipt", "Trace"),
        ],
    },
    "m55-core": {
        "fixture": HELPERS + "expected/M55ClearingArithmeticExpected.lean",
        "fixture_module": "Step4PR333Expected.M55ClearingArithmeticExpected",
        "fixture_namespace": "Step4PR333Expected.M55ClearingArithmetic.",
        "freeze": "13be9218945a27c878ad46d288a9e788db0885f7",
        "fixture_blob": "4b8c3cade4b388e44e5fea71bd96d1d994ddc963",
        "provenance": "PRESERVED_INDEPENDENT_13be9218_INIT_ONLY_FIXTURE",
        "rows": [
            (CONT + "m55_clearing_product_ne_zero", CONT + "M55ClearingArithmetic", "Nonzero"),
            (CONT + "m55_step_product_dvd", CONT + "M55ClearingArithmetic", "Divides"),
        ],
    },
    "selected-budget": {
        "fixture": REL + "expected/SelectedPrefixBudgetExpected.lean",
        "fixture_module": "Step4PR333IntegrationExpected.SelectedPrefixBudgetExpected",
        "fixture_namespace": "Step4PR333IntegrationExpected.SelectedPrefixBudget.",
        "freeze": None,
        "fixture_blob": None,
        "provenance": "SUPPLEMENTAL_LITERAL_EXPECTATION_AUTHORED_AT_INTEGRATION_NOT_HISTORICAL_FREEZE",
        "rows": [
            ("Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_near_aggregate_budget",
             "Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedPrefixBudget", "Aggregate"),
        ],
    },
    "s34": {
        "fixture": HELPERS + "expected/JointReceiptCompatibilityExpected.lean",
        "fixture_module": "Step4PR333Expected.JointReceiptCompatibilityExpected",
        "fixture_namespace": "Step4PR333Expected.JointReceiptCompatibility.",
        "freeze": "5793b631385bc572190119453e1bfef29d4703e1",
        "fixture_blob": "fb99ae6cd123bb939c4eb4deea38ab2530331893",
        "provenance": "PRESERVED_INDEPENDENT_5793b631_FIXTURE",
        "rows": [
            (S34 + "joint_defect_completion_of_tagged_row_pos_eighth", S34 + "JointReceiptCompatibility", "DefectEighth"),
            (S34 + "joint_paired_lower_of_tagged_row_pos", S34 + "JointReceiptCompatibility", "PairedLower"),
            (S34 + "joint_short_completion_compatibility", S34 + "JointReceiptCompatibility", "SourceCompatibility"),
        ],
    },
    "m55": {
        "fixture": REL + "expected/M55ActualExpected.lean",
        "fixture_module": "Step4PR333IntegrationExpected.M55ActualExpected",
        "fixture_namespace": "Step4PR333IntegrationExpected.M55Actual.",
        "freeze": None,
        "fixture_blob": None,
        "provenance": "SUPPLEMENTAL_LITERAL_EXPECTATION_AUTHORED_AT_INTEGRATION_NOT_HISTORICAL_FREEZE",
        "rows": [
            ("Data.m55_step_clearer_ne_zero", CONT + "M55ExplicitClearing", "Nonzero"),
            ("Data.m55_step_clearer_dvd", CONT + "M55ExplicitClearing", "Divides"),
            ("Data.m55_local_invariant_supply", CONT + "M55ActualInvariants", "LocalInvariantSupply"),
        ],
    },
}
ACCEPT = (
    "Running nanoda kernel on solution", "nanoda kernel accepts the solution",
    "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
    "Your solution is okay!",
)
EXPORT_SUPPORT = (
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Classical.choice", "Quot.sound",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.div", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
    "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def lean_path(module):
    return Path(module.replace(".", "/") + ".lean")


def imports(text):
    return [word for line in re.findall(r"^(?:(?:public|private) )?import\s+([^\n]+)", text, re.M)
            for word in line.split("--", 1)[0].split()]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "cannot load " + str(path))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def identity(repo, requested):
    head = git(repo, "rev-parse", requested + "^{commit}").decode().strip()
    require(head == git(repo, "rev-parse", "HEAD").decode().strip(), "requested head is not checkout HEAD")
    # pull_request GITHUB_SHA may identify GitHub's synthetic merge commit;
    # the workflow binds its explicitly checked-out source head separately.
    event_head = os.getenv("STEP4_SOURCE_SHA") or os.getenv("GITHUB_SHA")
    require(not event_head or event_head == head, "wrong Actions source head")
    require(not git(repo, "status", "--porcelain", "--untracked-files=no").strip(), "dirty tracked source")
    return {"head": head, "tree": git(repo, "rev-parse", head + "^{tree}").decode().strip(),
            "run_id": os.getenv("GITHUB_RUN_ID"), "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
            "optimized_python": not __debug__, "original_contract_discharge": [],
            "supplier_promotions": 0, "scientific_admission": False}


def authenticate_file(repo, head, relative):
    data = (repo / relative).read_bytes()
    require(data == git(repo, "show", head + ":" + relative), "working source differs from HEAD: " + relative)
    return {"git_blob": blob(data), "sha256": hashlib.sha256(data).hexdigest()}


def exact_reports(log, roots, marker, binder_marker):
    """Reject absent/duplicated comparisons rather than counting a green wrapper."""
    require(log.count(marker) == len(roots), "exact-type report denominator differs")
    matches = re.findall(re.escape(binder_marker) + r" ([\w.]+) (\d+)", log)
    require(len(matches) == len(roots) and sorted(name for name, _ in matches) == sorted(roots),
            "missing, duplicate or unrequested binder report")
    return {name: int(n) for name, n in matches}


def validate_stage_receipt(recorded, current, head, tree):
    require(recorded.get("head") == head and recorded.get("tree") == tree,
            "stage receipt belongs to a different source head/tree")
    require(recorded.get("sources") == current, "effective stage differs from authenticated source receipt")


class Commands:
    def __init__(self, cwd, out, env=None):
        self.cwd, self.out = cwd, out
        self.env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_ABORT_ON_PANIC": "1",
                    "LAKE_ARTIFACT_CACHE": "false", "PYTHONDONTWRITEBYTECODE": "1", **(env or {})}
        self.rows = []

    def run(self, label, args, *, reject=None, kernel_reject=False, timeout=None, stdout_file=None, env=None):
        log = self.out / (label + ".log")
        print("START", label, flush=True)
        start = time.monotonic()
        with log.open("wb") as handle:
            dest = Path(stdout_file).open("wb") if stdout_file else handle
            try:
                try:
                    result = subprocess.run(list(map(str, args)), cwd=self.cwd, env=env or self.env,
                                            stdout=dest, stderr=handle, timeout=timeout)
                    code = result.returncode
                except subprocess.TimeoutExpired:
                    code = 124
            finally:
                if stdout_file:
                    dest.close()
        self.rows.append({"label": label, "argv": list(map(str, args)), "exit_code": code,
                          "elapsed_seconds": time.monotonic() - start, "log_sha256": digest(log),
                          "stdout_sha256": digest(stdout_file) if stdout_file else None})
        save(self.out / "commands.json", self.rows)
        report = log.read_text(errors="replace")
        if kernel_reject:
            require(code == 1 and "sorryAx" in report and "axiom" in report.lower()
                    and "Your solution is okay!" not in report,
                    label + " did not reach forbidden-axiom rejection\n" + report[-12000:])
        elif reject is None:
            require(code == 0, f"{label} exit {code}\n" + report[-12000:])
        else:
            require(code != 0 and reject in report, label + " did not reject for the required reason\n" + report[-12000:])
        print("PASS", label, flush=True)
        return report


def helper_modules(repo, head):
    records = {}
    for path in [HELPERS + n for n in FROZEN_HELPERS] + [
        HELPERS + "replay_successor.py", HELPERS + "qualify_s34_joint_budget_isolated.py",
        "verification/s4-s34plus-integration/generic_replay.py", REL + "qualify.py"]:
        records[path] = authenticate_file(repo, head, path)
    for name, wanted in FROZEN_HELPERS.items():
        require(records[HELPERS + name]["git_blob"] == wanted, "reviewed helper changed: " + name)
    sys.path.insert(0, str(repo / HELPERS))
    from intake_successor import challenge, MARKER
    from m36_policy import parse_axiom_report
    from replay_successor import tracked_inventory, direct_elaboration_args, direct_elaboration_profile
    binders = load("geometry_binders", repo / HELPERS / "qualify_s34_joint_budget_isolated.py")
    graphs = load("geometry_graphs", repo / "verification/s4-s34plus-integration/generic_replay.py")
    return records, challenge, MARKER, parse_axiom_report, tracked_inventory, direct_elaboration_args, direct_elaboration_profile, binders, graphs


def write_comparator(out, rows, fixture_modules, scope):
    """Verification-only challenge placeholders never enter the candidate tree."""
    identifier_scope = scope.replace("-", "_")
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", identifier_scope) is not None,
            "scope cannot form a Lean comparator identifier")
    aliases = ["pr333_geometry_" + identifier_scope + "_" + str(i) for i in range(len(rows))]
    for name, solution in (("GeometryChallenge", False), ("GeometrySolution", True), ("GeometryInvalid", False)):
        lines = ["import " + module for module in fixture_modules]
        if solution:
            lines += ["import " + m for m in sorted({module for _, module, _ in rows})]
        lines += [f"theorem {alias} : {expected} := " + ("@" + root if solution else "by sorry")
                  for alias, (root, _, expected) in zip(aliases, rows, strict=True)]
        (out / (name + ".lean")).write_text("\n".join(lines) + "\n")
    save(out / "comparator.json", {"challenge_module": "GeometryChallenge", "solution_module": "GeometrySolution",
                                  "theorem_names": aliases, "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
                                  "enable_nanoda": True})
    save(out / "invalid-comparator.json", {"challenge_module": "GeometryChallenge", "solution_module": "GeometryInvalid",
                                          "theorem_names": aliases, "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
                                          "enable_nanoda": True})
    return {"aliases": aliases, "files": {p.name: digest(p) for p in
        [out / (n + ".lean") for n in ("GeometryChallenge", "GeometrySolution", "GeometryInvalid")]
        + [out / "comparator.json", out / "invalid-comparator.json"]}}


def source_join_probe(challenge, binders):
    """Check the actual nominal API separately from the independent literal API.

    The source-defined carrier is deliberately labelled here. It cannot serve
    as the independent literal expectation or discharge the original prose unit.
    """
    nominal = "GeometryOriginalS34Interface.Expected"
    current = S34 + "joint_short_completion_compatibility"
    literal = S34_JOIN["expected"] + "ExplicitConditional"
    header = ("import Lean\nimport " + S34_JOIN["fixture_module"] + "\nimport "
              + S34_JOIN["module"] + "\nimport " + S34 + "JointReceiptCompatibility\n"
              + binders.BINDERS + "\nnamespace GeometryOriginalS34Interface\n"
              + "def Expected : Prop :=\n"
              + "  ∀ {P : Parameters} (D : Data P) (tag : " + CONT + "M49TaggedReceipt D),\n"
              + "    " + S34 + "TaggedJointCompletion D tag\n"
              + "end GeometryOriginalS34Interface\n")
    text = header
    for root, expected in ((S34_JOIN["root"], nominal), (current, literal)):
        text += "\nexample : " + expected + " := @" + root + "\n"
        text += challenge(root, expected) + binders.binder_check(root, expected)
        text += "\n#print axioms " + root + "\n"
    text += ("\nopen Lean Elab Command in\nrun_cmd do\n"
             + "  if (← getEnv).contains `" + S34_JOIN["advertised_target"] + " then\n"
             + '    throwError "original advertised target now exists: review the comparison contract"\n'
             + '  logInfo "S34_ORIGINAL_ADVERTISED_TARGET_ABSENT"\n'
             + "\n#check @" + S34_JOIN["root"] + "\n"
             + "#print " + S34 + "TaggedJointCompletion\n")
    return text, nominal, current, literal


def compare_original_s34(out, commands, profile, challenge, binders, marker, parse_axioms):
    """Execute the source comparison and retain its exact mismatch and premise.

    A successful comparison means the distinction was checked. The original
    contract stays OPEN; a literal mismatch is not a mathematical counterexample.
    """
    text, nominal, current, literal = source_join_probe(challenge, binders)
    path = out / "S34OriginalSourceComparison.lean"
    path.write_text(text)
    report = commands.run("s34-original-nominal-and-literal-interfaces",
                         ["lake", "env", "lean", *profile["package"], path])
    roots = [S34_JOIN["root"], current]
    counts = exact_reports(report, roots, marker, "S34_BINDER_SIGNATURE_PASS")
    require(all(n == 3 for n in counts.values()), "S34 source interface binder census differs")
    require(report.count("S34_ORIGINAL_ADVERTISED_TARGET_ABSENT") == 1,
            "missing or duplicate original target status")
    axioms = {root: parse_axioms(root, report) for root in roots}
    require(all(a is not None for a in axioms.values()), "S34 source comparison axiom report missing/forbidden")
    base = "import Lean\nimport " + S34_JOIN["fixture_module"] + "\nimport " + S34_JOIN["module"] + "\n"
    for label, expected in (("literal-witness-mismatch", S34_JOIN["expected"] + "Conditional"),
                            ("supplied-tag-is-not-existence", S34_JOIN["expected"] + "WithoutSuppliedTag")):
        probe = out / ("S34Original-" + label + ".lean")
        probe.write_text(base + challenge(S34_JOIN["root"], expected))
        commands.run("s34-original-" + label, ["lake", "env", "lean", *profile["package"], probe],
                     reject="M27 exact elaborated type mismatch")
    wrong = out / "S34OriginalExplicitBinderNegative.lean"
    wrong.write_text(base + binders.BINDERS + "\ndef GeometryOriginalWrongBinder : Prop :=\n"
        + "  ∀ (P : Parameters) (D : Data P) (tag : " + CONT + "M49TaggedReceipt D),\n"
        + "    " + S34 + "TaggedJointCompletion D tag\n"
        + challenge(S34_JOIN["root"], "GeometryOriginalWrongBinder")
        + binders.binder_check(S34_JOIN["root"], "GeometryOriginalWrongBinder"))
    commands.run("s34-original-implicit-parameter", ["lake", "env", "lean", *profile["package"], wrong],
                 reject="S34_BINDER_MISMATCH")
    result = {"schema": "PR333_S34_08_LITERAL_SOURCE_COMPARISON_V1", "unit_id": "S34.08",
              "status": "PASS_SOURCE_COMPARISON_ORIGINAL_OBLIGATION_OPEN", "actual_root": S34_JOIN["root"],
              "actual_module": S34_JOIN["module"], "advertised_target": S34_JOIN["advertised_target"],
              "advertised_target_status": "ABSENT_NO_TARGET_FABRICATED",
              "actual_nominal_interface": "PASS_EXACT_TYPE_AND_BINDERS_SOURCE_DEFINED_CARRIER",
              "independent_literal_expectation": S34_JOIN["expected"] + "Conditional",
              "original_literal_comparison": "EXACT_TYPE_MISMATCH_NOT_A_MATHEMATICAL_COUNTEREXAMPLE",
              "separate_literal_root": current, "separate_literal_comparison": "PASS_CONDITIONAL",
              "required_input": "M49TaggedReceipt D", "input_tag_constructed": False,
              "binder_counts": counts, "axioms": axioms, "same_tag_negative_control": "PASS",
              "fixture_provenance": "SUPPLEMENTAL_LITERAL_EXPECTATION_NOT_HISTORICAL_FREEZE",
              "original_root_dependency_closure": "NOT_QUALIFIED_BY_THIS_DIAGNOSTIC_COMPARISON",
              "original_contract_discharge": [], "scientific_admission": False, "proof_acceptance": False,
              "probe_sha256": digest(path)}
    save(out / "s34-original-source-comparison.json", result)
    return result


def stock(args):
    repo, stage, out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    require(stage != repo and stage.is_dir(), "use a separately prepared stage")
    require(not out.exists() and not out.is_relative_to(stage), "use fresh output outside stage")
    require(not os.environ.get("LEAN_PATH"), "inherited LEAN_PATH can expose stale project objects")
    out.mkdir(parents=True)
    state = {"status": "RUNNING", "scope": args.scope, "stock": "NOT_RUN", "dependency_closure": "NOT_RUN",
             "fresh_stock_kernel": "NOT_RUN", "alternate_kernel": "NOT_RUN", "independent_repeat": "NOT_RUN",
             "proof_acceptance": False, "S34.08": "OPEN_ORIGINAL_COMPARISON_NOT_DISCHARGED"}
    save(out / "receipt.json", state)
    try:
        ident = identity(repo, args.head)
        state.update(ident)
        head = ident["head"]
        recs, challenge, marker, parse_axioms, inventory, elab_args, elab_profile, binders, graphs = helper_modules(repo, head)
        recorded = json.loads(args.source_receipt.read_bytes())
        before = inventory(stage)
        validate_stage_receipt(recorded, before, head, ident["tree"])
        require(not (stage / ".lake/build").is_symlink(), "symlinked project build directory")
        require(not any(p.is_symlink() or p.name.endswith(".olean") or ".olean." in p.name
                        for p in (stage / ".lake/build").rglob("*")), "inherited project proof objects")
        spec = SCOPES[args.scope]
        rows = [(root, module, spec["fixture_namespace"] + target) for root, module, target in spec["rows"]]
        source_paths = sorted({lean_path(m).as_posix() for _, m, _ in rows})
        extra_fixtures = {}
        if args.scope == "s34":
            source_paths.append(lean_path(S34_JOIN["module"]).as_posix())
            extra_fixtures[S34_JOIN["fixture_module"]] = (repo / S34_JOIN["fixture"]).read_bytes()
            recs[S34_JOIN["fixture"]] = authenticate_file(repo, head, S34_JOIN["fixture"])
            contract_path = HELPERS + "CONTRACTS.json"
            recs[contract_path] = authenticate_file(repo, head, contract_path)
            require(recs[contract_path]["git_blob"] == "35e3a76164f898cb8fac8183827d52e953d46e92",
                    "original S34 registry changed")
            unit = [u for u in json.loads((repo / contract_path).read_bytes())["units"] if u["unit_id"] == "S34.08"]
            require(len(unit) == 1 and unit[0]["role"] == "OPEN_SOURCE_JOIN_TARGET"
                    and unit[0]["planned_root"] == S34_JOIN["root"]
                    and unit[0]["planned_file"] == lean_path(S34_JOIN["module"]).as_posix()
                    and unit[0]["target_definition"] == S34_JOIN["advertised_target"],
                    "original S34 source-join routing differs")
        for path in [spec["fixture"], *source_paths]:
            recs[path] = authenticate_file(repo, head, path)
        for path in source_paths:
            require((stage / path).read_bytes() == git(repo, "show", head + ":" + path),
                    "staged candidate differs from final head: " + path)
        for path, expected_blob in spec.get("frozen_candidates", {}).items():
            require(recs[path]["git_blob"] == expected_blob, "reviewed candidate source pin changed: " + path)
        fixture = (repo / spec["fixture"]).read_bytes()
        if args.scope == "scalar":
            require(imports((repo / source_paths[0]).read_text()) ==
                    ["Mathlib.Data.Real.Basic", "Mathlib.Tactic.Linarith"], "unexpected scalar candidate imports")
            require(not any(m.startswith(PROJECT) for m in imports(fixture.decode())),
                    "scalar literal fixture depends on project source")
        if args.scope == "m55-core":
            require(imports(fixture.decode()) == ["Init"]
                    and all(imports((repo / p).read_text()) == ["Init"] for p in source_paths),
                    "M55 arithmetic source/fixture must import only Init")
        if spec["freeze"]:
            git(repo, "merge-base", "--is-ancestor", spec["freeze"], head)
            require(fixture == git(repo, "show", spec["freeze"] + ":" + spec["fixture"])
                    and blob(fixture) == spec["fixture_blob"], "fixture differs from its independent freeze")
        fixture_compatibility = {}
        if args.scope == "s34":
            compatibility_path = REL + "fixture_compatibility.py"
            recs[compatibility_path] = authenticate_file(repo, head, compatibility_path)
            compatibility = load("geometry_fixture_compatibility", repo / compatibility_path)
            fixture, fixture_compatibility[spec["fixture"]] = compatibility.materialize(spec["fixture"], fixture)
            supplemental_path = S34_JOIN["fixture"]
            supplemental_module = S34_JOIN["fixture_module"]
            extra_fixtures[supplemental_module], fixture_compatibility[supplemental_path] = \
                compatibility.materialize(supplemental_path, extra_fixtures[supplemental_module])
        for path, frozen_blob in spec.get("frozen_dependencies", {}).items():
            recs[path] = authenticate_file(repo, head, path)
            require(recs[path]["git_blob"] == frozen_blob
                    and git(repo, "show", spec["freeze"] + ":" + path) == (repo / path).read_bytes()
                    and (stage / path).read_bytes() == (repo / path).read_bytes(),
                    "frozen fixture prerequisite changed: " + path)
        config = {name: (stage / name).read_bytes() for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
        require(config["lean-toolchain"].decode().strip() == "leanprover/lean4:v4.35.0", "wrong compiler epoch")
        manifest = json.loads(config["lake-manifest.json"])
        require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [MATHLIB], "wrong Mathlib pin")
        package_records = {}
        for p in manifest["packages"]:
            require(p["type"] == "git" and p["name"] not in package_records, "invalid dependency inventory")
            path = stage / ".lake/packages" / p["name"]
            require(git(path, "rev-parse", "HEAD").decode().strip() == p["rev"], "dependency checkout pin mismatch: " + p["name"])
            require(not git(path, "diff", "--name-only", "HEAD").strip(), "modified dependency source: " + p["name"])
            package_records[p["name"]] = p["rev"]
        profile = elab_profile("compact", config["lakefile.toml"])
        commands = Commands(stage, out)
        version = commands.run("compiler-version", ["lake", "env", "lean", "--version"])
        require(re.search(r"\bversion 4\.35\.0,", version) and COMMIT in version, "wrong compiler binary")
        compiler_prefix = Path(commands.run("compiler-prefix", ["lake", "env", "lean", "--print-prefix"]).strip())
        state.update({"sources": recs, "source_receipt_sha256": digest(args.source_receipt),
                      "fixture_provenance": spec["provenance"], "fixture_freeze": spec["freeze"],
                      "fixture_compatibility": fixture_compatibility,
                      "configuration_sha256": {n: hashlib.sha256(b).hexdigest() for n, b in config.items()},
                      "compiler": version.strip(), "package_source_revisions": package_records,
                      "compiler_binary_sha256": digest(compiler_prefix / "bin/lean"),
                      "init_object_sha256": digest(compiler_prefix / "lib/lean/Init.olean"),
                      "dependency_object_provenance": "REUSED_PACKAGE_OBJECTS_NOT_INDEPENDENTLY_AUTHENTICATED_BY_THIS_GATE",
                      "preexisting_project_objects": 0, "root_count": len(rows), "rows": rows})
        save(out / "receipt.json", state)

        # Determine the actual import cone and compile each project module once.
        candidates = {m for _, m, _ in rows}
        if args.scope == "s34":
            candidates.add(S34_JOIN["module"])
        seen, visiting = set(), set()
        def cone(module):
            if module in seen:
                return
            require(module not in visiting, "project import cycle: " + module)
            visiting.add(module)
            path = stage / lean_path(module)
            require(path.is_file(), "missing project dependency source: " + module)
            for dep in imports(path.read_text()):
                if dep.startswith(PROJECT):
                    cone(dep)
            visiting.remove(module)
            seen.add(module)
        fixture_deps = sorted({m for data in [fixture, *extra_fixtures.values()]
                               for m in imports(data.decode()) if m.startswith(PROJECT)})
        for module in fixture_deps:
            cone(module)
        fixture_cone = set(seen)
        require(not fixture_cone.intersection(candidates), "expected fixture depends on candidate proof modules")
        for module in candidates:
            cone(module)
        project_modules = sorted(seen)
        build_seen = set()
        def build(module):
            if module in build_seen:
                return
            path = lean_path(module)
            for dep in imports((stage / path).read_text()):
                if dep.startswith(PROJECT):
                    build(dep)
            obj = stage / ".lake/build/lib/lean" / path.with_suffix(".olean")
            require(not obj.exists(), "unaccounted inherited object: " + module)
            obj.parent.mkdir(parents=True, exist_ok=True)
            commands.run("build-" + module, ["lake", "env", "lean", *elab_args(path.as_posix(), profile),
                                            "-o", obj, path])
            require(obj.exists(), "build produced no object: " + module)
            build_seen.add(module)
        for module in fixture_deps:
            build(module)
        expected_inventory = dict(before)
        def add_fixture(module, data, label):
            path = lean_path(module)
            target = stage / path
            require(not target.exists() or target.read_bytes() == data, "conflicting fixture in stage: " + module)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            expected_inventory[path.as_posix()] = hashlib.sha256(data).hexdigest()
            obj = stage / ".lake/build/lib/lean" / path.with_suffix(".olean")
            require(not obj.exists(), "inherited fixture object: " + module)
            obj.parent.mkdir(parents=True, exist_ok=True)
            commands.run(label, ["lake", "env", "lean", *elab_args(path.as_posix(), profile), "-o", obj, path])
        add_fixture(spec["fixture_module"], fixture, "compile-independent-fixture-first")
        for module, data in extra_fixtures.items():
            add_fixture(module, data, "compile-supplemental-source-join-fixture-first")
        for module in sorted(candidates):
            build(module)
        common = "import Lean\nimport " + spec["fixture_module"] + "\n"
        common += "".join("import " + module + "\n" for module in sorted(candidates)) + binders.BINDERS
        text = common
        for root, _, expected in rows:
            text += f"\nexample : {expected} := @{root}\n" + challenge(root, expected)
            text += binders.binder_check(root, expected) + "\n#print axioms " + root + "\n"
        probe = out / "GeometryExact.lean"
        probe.write_text(text)
        objects = out / "objects"
        objects.mkdir()
        report = commands.run("exact-types-binders-axioms", ["lake", "env", "lean", *profile["package"],
            "--root=" + str(out), "-o", objects / "GeometryExact.olean", probe])
        signatures = exact_reports(report, [r for r, _, _ in rows], marker, "S34_BINDER_SIGNATURE_PASS")
        if args.scope == "selected-budget":
            require(signatures[rows[0][0]] == 21, "selected scalar must retain all 21 explicit binders")
        axioms = {root: parse_axioms(root, report) for root, _, _ in rows}
        require(all(a is not None for a in axioms.values()), "missing or forbidden axiom report")

        # Real Lean negative controls; unavailable imports never count as rejection.
        control = "import Lean\n" + binders.BINDERS + "\nnamespace GeometryControl\n" \
            "def Expected : Prop := ∀ n : Nat, n = n\ndef Wrong : Prop := False\n" \
            "theorem good (n : Nat) : n = n := rfl\ntheorem implicitArg {n : Nat} : n = n := rfl\n" \
            "theorem extraWitness (n other : Nat) : n = n := rfl\nend GeometryControl\n"
        for label, root, expected, reject in [
            ("positive", "GeometryControl.good", "GeometryControl.Expected", None),
            ("wrong-proposition", "GeometryControl.good", "GeometryControl.Wrong", "M27 exact elaborated type mismatch"),
            ("implicit-binder", "GeometryControl.implicitArg", "GeometryControl.Expected", "S34_BINDER_MISMATCH"),
            ("independent-extra-witness", "GeometryControl.extraWitness", "GeometryControl.Expected", "M27 exact elaborated type mismatch"),
        ]:
            path = out / (label + ".lean")
            path.write_text(control + challenge(root, expected) + binders.binder_check(root, expected))
            commands.run("control-" + label, ["lake", "env", "lean", path], reject=reject)
        if args.scope == "s34":
            # Keep the actual prefix r but choose completion from another tag.
            # This mutation must be rejected by the literal witness comparison.
            mutant = fixture.decode().replace("Step4PR333Expected.JointReceiptCompatibility", "GeometrySplitWitness")
            require(mutant.count("let c := r.completion") == 1, "same-tag mutation anchor changed")
            mutant = mutant.replace("(r : M49TaggedReceipt D),", "(r : M49TaggedReceipt D) (other : M49TaggedReceipt D),")
            mutant = mutant.replace("let c := r.completion", "let c := other.completion")
            mutant = re.sub(r"^(?:(?:public|private) )?import\s+[^\n]+\n", "", mutant, flags=re.M)
            path = out / "SplitWitnessNegative.lean"
            path.write_text(common + mutant + challenge(rows[2][0], "GeometrySplitWitness.SourceCompatibility"))
            commands.run("control-actual-split-tag", ["lake", "env", "lean", path],
                         reject="M27 exact elaborated type mismatch")
            state["S34.08_comparison"] = compare_original_s34(
                out, commands, profile, challenge, binders, marker, parse_axioms)
        if args.scope == "m55":
            # A different integer for each local test is a changed theorem type.
            mutant = fixture.decode().replace("Step4PR333IntegrationExpected.M55Actual", "GeometryPerTestClearing")
            integer = "    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧\n"
            local = "        {p : ℕ} [Fact p.Prime] [PadicPlace p],\n"
            require(mutant.count(integer) == mutant.count(local) == 1, "uniform-integer mutation anchor changed")
            mutant = mutant.replace(integer, "").replace(local, local + "    " + integer)
            mutant = re.sub(r"^(?:(?:public|private) )?import\s+[^\n]+\n", "", mutant, flags=re.M)
            path = out / "PerTestClearingNegative.lean"
            path.write_text(common + mutant + challenge(rows[2][0], "GeometryPerTestClearing.LocalInvariantSupply"))
            commands.run("control-moving-clearing-integer", ["lake", "env", "lean", path],
                         reject="M27 exact elaborated type mismatch")

        add_fixture("Step4Closure", (repo / HELPERS / "Step4Closure.lean").read_bytes(), "compile-four-channel-extractor")
        roots = [(r, m) for r, m, _ in rows]
        graph = out / "dependency-closure.jsonl"
        closure_driver = out / "GeometryClosure.lean"
        closure_driver.write_text("import Step4Closure\n" + "".join("import " + m + "\n" for m in sorted(candidates))
            + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
            + "  Step4Closure.exportClosure #[\n" + ",\n".join("    (`" + r + ", `" + m + ")" for r, m in roots)
            + "\n  ] " + json.dumps(str(graph)) + "\n")
        commands.run("four-channel-closure", ["lake", "env", "lean", "--tstack=400000", closure_driver])
        closure = graphs.validate_graph(graph, roots, project_modules)
        if args.scope == "m55-core":
            with graph.open() as stream:
                origins = {row["module"] for line in stream if "module" in (row := json.loads(line))}
            require(all(origin in candidates or origin == "Init" or origin.startswith("Init.") for origin in origins),
                    "M55 arithmetic closure contains a non-Init external origin")
            require(closure["project_declarations"] == sorted(r for r, _, _ in rows),
                    "M55 arithmetic closure contains an additional project declaration")
        with graph.open("rb") as src, gzip.open(str(graph) + ".gz", "wb") as dst:
            shutil.copyfileobj(src, dst)
        graph.unlink()
        state.update({"stock": "PASS", "exact_types": "PASS", "binder_signatures": signatures,
                      "axioms": axioms, "negative_controls": "PASS", "fixture_before_candidate": True,
                      "dependency_closure": "PASS", "closure": closure,
                      "route_independence": "NOT_CLAIMED_CONDITIONAL_SUPPORT_SCOPE"})
        save(out / "receipt.json", state)
        if not args.skip_fresh_kernel:
            commands.run("fresh-stock-kernel", ["lake", "env", "bash", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh --verbose GeometryExact',
                "_", objects])
            state["fresh_stock_kernel"] = "PASS"
        require(inventory(stage) == expected_inventory, "stage source drift during qualification")
        require(all((stage / n).read_bytes() == data for n, data in config.items()), "configuration drift")
        for path, hashes in recs.items():
            require(digest(repo / path) == hashes["sha256"], "source drift: " + path)
        state["staged_source_hashes"] = expected_inventory
        state["object_hashes"] = {p.relative_to(stage).as_posix(): digest(p) for p in
            (stage / ".lake/build/lib/lean").rglob("*") if p.is_file()}
        state["comparator"] = write_comparator(out, rows, [spec["fixture_module"]], args.scope)
        state["status"] = "PASS_STOCK_EXACT_AXIOMS_CLOSURE" + ("_FRESH" if not args.skip_fresh_kernel else "")
        save(out / "receipt.json", state)
    except Exception:
        state.update({"status": "FAILED_OR_BLOCKED", "failure": traceback.format_exc()})
        save(out / "receipt.json", state)
        raise


def run_generic_pass(runner, repo, head, work, out, number, lean, cache):
    """Keep embedded source locations stable without reusing proof objects.

    Lean objects can contain the absolute source filename. Each pass starts at
    the same absent logical work path; its untouched outputs are archived only
    after the inner verifier succeeds. Raw object hashes remain the comparison.
    """
    require(number in (1, 2), "unexpected generic repeat number")
    active = work / "active"
    archived = work / ("run-" + str(number))
    require(not active.exists() and not archived.exists(), "generic pass work must be fresh")
    runner.qualify(repo, head, active, out / ("run-" + str(number)),
                   "verification/s4-m48-generic/GenericSupportChecks.lean", True,
                   lean.resolve(), cache.resolve(),
                   repo / "verification/s4-s34plus-integration/expected/S4GenericExpected.lean")
    require(active.is_dir(), "successful generic runner did not create its work directory")
    active.rename(archived)


def generic(args):
    repo, work, out = args.repo.resolve(), args.work.resolve(), args.out.resolve()
    require(not work.exists() and not out.exists(), "generic work and receipt directories must be fresh")
    work.mkdir(parents=True)
    out.mkdir(parents=True)
    state = {"status": "RUNNING", "scope": "s4-canonical-9-and-compatibility-3", "root_count": 12,
             "alternate_kernel": "NOT_RUN", "independent_dependency_repeat": "NOT_RUN", "proof_acceptance": False}
    save(out / "receipt.json", state)
    try:
        state.update(identity(repo, args.head))
        head = state["head"]
        source = "verification/s4-s34plus-integration/generic_replay.py"
        state["runner"] = authenticate_file(repo, head, source)
        state["central_runner"] = authenticate_file(repo, head, REL + "qualify.py")
        runner = load("geometry_canonical_runner", repo / source)
        git(repo, "merge-base", "--is-ancestor", runner.FIXTURE_FREEZE, head)
        for filename in ("S4GenericExpected.lean", "QuotientCompatibilityExpected.lean"):
            relative = "verification/s4-s34plus-integration/expected/" + filename
            require((repo / relative).read_bytes() == git(repo, "show", runner.FIXTURE_FREEZE + ":" + relative),
                    "generic fixture differs from independent freeze: " + filename)
        receipts = []
        for n in (1, 2):
            run_generic_pass(runner, repo, head, work, out, n, args.lean, args.cache)
            receipt = json.loads((out / ("run-" + str(n)) / "receipt.json").read_bytes())
            require(receipt["source_commit"] == head and receipt["source_tree"] == state["tree"], "generic source mismatch")
            require(receipt["status"] == "PASS_LOCAL_STOCK_EXACT_CLOSURE_FRESH", "generic run incomplete")
            require(receipt["compatibility"]["status"] == "PASS_STOCK_EXACT_BINDERS_AXIOMS_CLOSURE", "three compatibility APIs incomplete")
            require(len(receipt["closure"]["roots"]) == 9 and len(receipt["compatibility"]["closure"]["roots"]) == 3,
                    "generic denominator differs from nine plus three")
            receipts.append(receipt)
        for key in ("source_inventory", "objects"):
            require(receipts[0][key] == receipts[1][key], "fresh generic runs differ: " + key)
        require(receipts[0]["closure"]["sha256"] == receipts[1]["closure"]["sha256"]
                and receipts[0]["compatibility"]["closure"]["sha256"] == receipts[1]["compatibility"]["closure"]["sha256"],
                "generic closure graph changed on repeat")
        state.update({"status": "PASS_TWELVE_STOCK_EXACT_CLOSURE_FRESH_REPEAT", "stock": "PASS",
                      "exact_types": "PASS", "dependency_closure": "PASS", "fresh_stock_kernel": "PASS",
                      "fresh_candidate_repeat": "PASS_SAME_HOST_AND_DEPENDENCY_CACHE",
                      "receipt_sha256": {"run-" + str(n): digest(out / ("run-" + str(n)) / "receipt.json") for n in (1, 2)},
                      "independent_dependency_repeat": "NOT_RUN_SAME_CACHE", "original_contract_discharge": []})
        rows = [(runner.PREFIX + name, module, "S4GenericExpected." + expected)
                for name, expected, module in runner.ROWS]
        rows += [(runner.PREFIX + name, runner.PREFIX + "ValuationQuotientCompatibility",
                  "S4S34PlusIntegrationExpected.QuotientCompatibility." + expected)
                 for name, expected in (("exists_irredundant_span_modulo", "Extraction"),
                                        ("independent_of_irredundant_span_modulo", "Independence"),
                                        ("exists_irredundant_quotient_pivot_matrix", "ScalarMatrix"))]
        require(len(rows) == len({r for r, _, _ in rows}) == 12, "combined generic root population drift")
        state["rows"] = rows
        state["comparator"] = write_comparator(out, rows,
            ["S4GenericExpected", "QuotientCompatibilityExpected"], "generic")
        state["alternate_inputs"] = {"kind": "isolated-generic-objects", "cache": str(args.cache.resolve()),
            "objects": str(work / "run-1/objects"), "object_hashes": receipts[0]["objects"],
            "source_inventory": receipts[0]["source_inventory"], "packages": receipts[0]["packages"]}
        save(out / "receipt.json", state)
    except Exception:
        state.update({"status": "FAILED_OR_BLOCKED", "failure": traceback.format_exc()})
        save(out / "receipt.json", state)
        raise


def alternate(args):
    repo, stage, stock_out, out = args.repo.resolve(), args.stage.resolve(), args.stock.resolve(), args.out.resolve()
    require(not out.exists() and not out.is_relative_to(stage), "alternate output must be fresh outside stage")
    out.mkdir(parents=True)
    state = {"status": "RUNNING", "alternate_kernel": "NOT_RUN", "proof_acceptance": False,
             "scientific_admission": False, "original_contract_discharge": []}
    save(out / "receipt.json", state)
    try:
        state.update(identity(repo, args.head))
        receipt = json.loads((stock_out / "receipt.json").read_bytes())
        require(receipt["head"] == state["head"] and receipt["tree"] == state["tree"], "stock source differs")
        generic_scope = receipt["scope"] == "s4-canonical-9-and-compatibility-3"
        extra_objects = None
        if generic_scope:
            require(receipt["status"] == "PASS_TWELVE_STOCK_EXACT_CLOSURE_FRESH_REPEAT", "generic stock is incomplete")
            inputs = receipt["alternate_inputs"]
            require(inputs["kind"] == "isolated-generic-objects" and stage == Path(inputs["cache"]),
                    "generic comparator must use its recorded compact dependency stage")
            extra_objects = Path(inputs["objects"])
            for path, sha in inputs["object_hashes"].items():
                require(digest(extra_objects / path) == sha, "generic object changed: " + path)
            for path, hashes in inputs["source_inventory"].items():
                require(authenticate_file(repo, state["head"], path) == hashes, "generic source changed: " + path)
            for package in inputs["packages"]:
                path = Path(package["source"])
                require(git(path, "rev-parse", "HEAD").decode().strip() == package["revision"], "generic dependency revision drift")
                require(not git(path, "diff", "--name-only", "HEAD").strip(), "generic dependency source drift")
        else:
            require(receipt["scope"] in SCOPES and receipt["status"].startswith("PASS_STOCK_EXACT_AXIOMS_CLOSURE"),
                    "expected successful actual-geometry stock receipt")
            authenticate_file(repo, state["head"], HELPERS + "replay_successor.py")
            sys.path.insert(0, str(repo / HELPERS))
            from replay_successor import tracked_inventory
            require(tracked_inventory(stage) == receipt["staged_source_hashes"], "stage changed after stock check")
            for path, sha in receipt["object_hashes"].items():
                require(digest(stage / path) == sha, "stock project object changed: " + path)
        for path, sha in receipt["comparator"]["files"].items():
            require(digest(stock_out / path) == sha, "comparator input changed: " + path)
            shutil.copyfile(stock_out / path, out / path)
        preflight = "verification/opica-native-terminal/checker-preflight.sh"
        state["preflight"] = authenticate_file(repo, state["head"], preflight)
        commands = Commands(stage, out, {"COMPARATOR_BWRAP": "/usr/bin/bwrap"})
        version = commands.run("compiler", ["lake", "env", "lean", "--version"])
        require(COMMIT in version and "4.35.0" in version, "alternate compiler epoch differs")
        commands.run("sandbox-preflight", ["bash", repo / preflight, out / "preflight"])
        state["preflight_status"] = "PASS"
        save(out / "receipt.json", state)
        objects = out / "objects"
        objects.mkdir()
        targets = [*EXPORT_SUPPORT, *receipt["comparator"]["aliases"]]
        def lean_command(*arguments):
            if extra_objects is None:
                return ["lake", "env", "lean", *arguments]
            return ["lake", "env", "bash", "-c",
                    'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_", extra_objects, *arguments]
        for module in ("GeometryChallenge", "GeometrySolution", "GeometryInvalid"):
            commands.run("compile-" + module, lean_command("-j1", "--root=" + str(out),
                "-o", objects / (module + ".olean"), out / (module + ".lean")))
            extra_path = str(objects) + (os.pathsep + str(extra_objects) if extra_objects else "")
            commands.run("export-" + module, ["lake", "env", "bash", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"', "_", extra_path,
                module, "--", *targets], stdout_file=out / (module + ".ndjson"))
        command = ["lake", "comparator", "--config", out / "comparator.json",
                   "--challenge-from-export=" + str(out / "GeometryChallenge.ndjson"),
                   "--solution-from-export=" + str(out / "GeometrySolution.ndjson")]
        report = commands.run("nanoda-and-default", command)
        require(all(line in report.splitlines() for line in ACCEPT), "missing actual kernel acceptance markers")
        invalid = ["lake", "comparator", "--config", out / "invalid-comparator.json",
                   "--challenge-from-export=" + str(out / "GeometryChallenge.ndjson"),
                   "--solution-from-export=" + str(out / "GeometryInvalid.ndjson")]
        commands.run("forbidden-axiom-negative-export", invalid, kernel_reject=True)
        state.update({"status": "PASS_NANODA_AND_DEFAULT_WITH_NEGATIVE_EXPORT", "alternate_kernel": "PASS",
                      "stock_receipt_sha256": digest(stock_out / "receipt.json"), "scope": receipt["scope"],
                      "root_count": receipt["root_count"], "negative_export": "REJECTED_SORRY_AXIOM",
                      "exports": {p.name: digest(p) for p in out.glob("*.ndjson")}})
        save(out / "receipt.json", state)
    except Exception:
        state.update({"status": "FAILED_OR_BLOCKED", "failure": traceback.format_exc()})
        save(out / "receipt.json", state)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name, fn in (("stock", stock), ("generic", generic), ("alternate", alternate)):
        p = sub.add_parser(name)
        p.add_argument("--repo", type=Path, default=REPO)
        p.add_argument("--head", default="HEAD")
        p.add_argument("--out", type=Path, required=True)
        p.set_defaults(run=fn)
        if name == "stock":
            p.add_argument("--scope", choices=sorted(SCOPES), required=True)
            p.add_argument("--stage", type=Path, required=True)
            p.add_argument("--source-receipt", type=Path, required=True)
            p.add_argument("--skip-fresh-kernel", action="store_true", help="record fresh kernel NOT_RUN explicitly")
        elif name == "generic":
            p.add_argument("--work", type=Path, required=True)
            p.add_argument("--cache", type=Path, required=True)
            p.add_argument("--lean", type=Path, required=True)
        else:
            p.add_argument("--stage", type=Path, required=True)
            p.add_argument("--stock", type=Path, required=True)
    args = parser.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
