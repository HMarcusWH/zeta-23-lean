"""Compile the paper implementations on the compact epoch and compare their frozen endpoints."""
import argparse
from collections import Counter
import json
import os
import re
import tempfile
from pathlib import Path

from closure_successor import AXIOMS, sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from qualify_shared import CONT, source, toolchain
from qualify_shared_alternate import check_markers, export_module
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from s3_execution import ARCHIVED_ANALYTIC_ROOTS, DIRS, REPO, build_module, git, identity, run, save

BASE = "50e1693bdd74938fe67e0b6c1bdd3ab36caad7cf"
S34 = "Zeta23Arithmetic.Research.Step4Compression.S34Plus."
GWIN = "Zeta23.Step4Compression.Analytic.GWIN."
PERRON = "Zeta23.Step4Compression.Analytic.Perron."
WEIGHT = "Zeta23.Step4Compression.Weighted."
S5 = "Zeta23.Step4Compression.Native.S5."
S5P = "Zeta23.Step4Compression.Native.S5Prefix."
# Each group runs in its own clean stage. Supporting lemmas have their own
# axiom reports. Frozen interfaces additionally have separate kernel exports.
MODULES = {
    "native-prefix": {S5P+"MertensBound": ["signedPrefix_eq_mertens_sub", "prefixMaxAll_le_of_mertens_bound",
                                              "cofinal_prefixMaxAll_of_mertens"]},
    "long": {S34+"IndependentSupplier": ["long_forms_five_halves_via_trace", "long_forms_independent"]},
    "selector": {
        GWIN+"FixedPrimeTail": ["deterministic_linear_selector", "deterministic_quadratic_selector",
                                "deterministic_linear_selector_abs", "deterministic_quadratic_selector_abs"],
        CONT+"FixedPrimeBalancedSelector": ["m50_restricted_of_eighth_power", "m50_restricted_of_stretched_exponential",
            "m50_schedule_of_eighth_power", "balanced_good_iff_pointwise_window_good",
            "parameter_upper_of_fixed_pair_window", "countRich_balanced_windows_of_eighth_power"],
        CONT+"M51M50Handoff": ["m51_restricted_selector_candidate"]},
    "prime": {
        PERRON+"ResidueSummability": ["summable_smoothed_residue_of_unit_count",
                                     "summable_norm_residue_of_cardinality_count"],
        PERRON+"FiniteAbel": ["finite_abel_perron"],
        PERRON+"BoundaryResidues": ["smoothed_kernel_sum", "boundary_bound_of_residues",
                                    "eighth_bound_of_centered_formula"],
        CONT+"BoundaryPrimePopulation": ["primeError_centered_kernel", "primeError_centered_integral",
                                         "primeError_eighth_of_shifted_formula",
                                         "primeError_eighth_of_counted_formula", "good_of_eighth_bound",
                                         "populations_of_eighth_bound"],
        CONT+"AttributedPrimePopulation": ["tolerance_of_attributed_prime_estimate",
                                           "population_via_attributed_prime_estimate"]},
    "normalization": {
        CONT+"M48ProjectedRank": ["projected_index_dvd_of_generators", "translated_index_dvd_of_generators"],
        CONT+"M48ServedObstruction": ["Data.collisionSum_ge_first_top_term", "Data.logB_pow_fifty_le_m",
            "m48_served_example", "m48_served_unmarked_expense", "m48_served_example_requires_retained_branch"],
        CONT+"M48ServedFixture": ["trial_division_certificates", "residue_certificates"],
        CONT+"M48UnmarkedScale": ["Data.zero_index_of_unmarked_scale",
            "Data.unmarkedScaleExponent_ramified_add_one_le"],
        CONT+"M48HybridNormalization": ["Data.exists_hybrid_rational_scale", "exists_m48_hybrid_normalization",
                                         "exists_m48_hybrid_normalization_sharp", "m50_tagged_supply_of_m48_hybrid"]},
}
# Expressions below use only definitions in the independently recorded base.
# Validate those files before using them on either side of the comparison.
FROZEN = {
    "native-prefix": [("mertens_prefix_bound", S5P+"prefixMaxAll_le_of_mertens_bound",
        f"∀ (α X B : ℝ), {S5}admissibleX X → 0 ≤ B → "
        "(∀ n : ℕ, (n : ℝ) ≤ X → "
        "abs ((Finset.range (n+1)).sum (fun m => (ArithmeticFunction.moebius m : ℝ))) ≤ B * Real.sqrt n) → "
        f"{S5P}prefixMaxAll α X ≤ 2 * B * Real.log X", [S5P+"Targets", S5+"Targets"])],
    "long": [("long_forms_independent", S34+"long_forms_independent", S34+"long_forms_independent_target",
              [S34+"Targets"])],
    "selector": [("restricted_selector", CONT+"m51_restricted_selector_candidate", CONT+"M50RestrictedSelector",
                  [CONT+"M50RestrictedSelectorData"])],
    "prime": [("fixed_prime_population", CONT+"population_via_attributed_prime_estimate",
               f"{WEIGHT}S1.countRich_good_supplier_target ∧ {WEIGHT}S1.countRich_good_supplier_null_sequence_target ∧ "
               f"{WEIGHT}S1.selected_prime_cofinal_supplier_target ∧ {WEIGHT}S2.selected_prime_pointwise_supplier_target",
               [WEIGHT+"S1.Targets", WEIGHT+"S2.Targets"])],
    "normalization": [("hybrid_supply", CONT+"m50_tagged_supply_of_m48_hybrid", CONT+"M50TaggedSupply",
                       [CONT+"M50TaggedRatesData"])],
}


# The compact-stage auditor traverses theorem types, bodies and structural
# recursors. These cuts distinguish the two fixed-prime paths on the same head.
CUTS = {
    "native-prefix": [(S5P+"prefixMaxAll_le_of_mertens_bound",
                       [S5P+"signedPrefix_eq_mertens_sub", S5P+"prefixMaxAll"], []),
                      (S5P+"cofinal_prefixMaxAll_of_mertens", [S5P+"prefixMaxAll_le_of_mertens_bound"], [])],
    "long": [(S34+"long_forms_independent",
              [CONT+"trace_common_period", CONT+"m49_forward_height", "Data.s3_heightLe_volume_ratio_sq_of_row_pos"],
              [CONT+"m49_exact_long_direct", "Data.integral_forms_long", "Data.m24_short_normalization_attributed"])],
    "selector": [(CONT+"m50_restricted_of_stretched_exponential",
                  [GWIN+"fixed_pair_window_of_stretched_exponential"], ["eventually_primeError_le_rpow"])],
    "prime": [(CONT+"population_via_attributed_prime_estimate", ["eventually_primeError_le_rpow"], []),
              (CONT+"primeError_eighth_of_shifted_formula", [PERRON+"boundary_bound_of_residues"],
               ["eventually_primeError_le_rpow", "star_inequality"])],
    "normalization": [(CONT+"m50_tagged_supply_of_m48_hybrid",
                       [CONT+"exists_m48_hybrid_normalization", "Data.zero_index_of_unmarked_scale",
                        CONT+"taggedSupply_iff_normalization_via_trace"], ["Data.m24_short_normalization_attributed"])],
}


def exact_type_probe(frozen):
    checks = []
    for alias, root, typ, _ in frozen:
        expected = "Step4PaperExpected." + alias
        checks.append(f"def {expected} : Prop := {typ}\nexample : {expected} := @{root}\n" +
                      challenge(root, expected))
    return "\n".join(checks)


def check_closure_markers(output, roots):
    marker = "PAPER_CHECKED_CLOSURE "
    reported = [line.partition(marker)[2].strip() for line in output.splitlines() if marker in line]
    require(Counter(reported) == Counter(roots), "incomplete dependency traversal")


def check_dependencies(stage, out, cuts, imports):
    run(stage, out, "build-auditor", ["lake", "build", "Zeta23.OPICANativeTerminal.AuditCore"])
    commands = []
    for root, required, forbidden in cuts:
        command = ["set_option maxHeartbeats 0 in", "set_option maxRecDepth 8192 in", "run_cmd do",
                   f"  let deps ← liftTermElabM (OPICANativeTerminalAudit.closure `{root})"]
        for name in required:
            command.append(f'  unless deps.contains `{name} do throwError "expected dependency {name}"')
        for name in forbidden:
            command.append(f'  if deps.contains `{name} then throwError "excluded dependency {name}"')
        command.append(f'  logInfo "PAPER_CHECKED_CLOSURE {root}"')
        commands.append("\n".join(command))
    probe = out / "Dependencies.lean"
    probe.write_text("import Zeta23.OPICANativeTerminal.AuditCore\n" + imports +
                     "open Lean Elab Command\n" + "\n".join(commands) + "\n")
    log = run(stage, out, "dependency-cuts", ["lake", "env", "lean", "--tstack=400000", str(probe)])
    output = log.read_text()
    check_closure_markers(output, [root for root, _, _ in cuts])
    return sha256(log)


def long_build_plan(stage, target):
    """Partition the frozen S3 driver's import order without widening Lake's globs."""
    retained, direct = [], []
    seen, visiting = set(), set()

    def visit(module, archived_parent=False):
        if module in seen:
            return
        require(module not in visiting, "cyclic paper import: " + module)
        visiting.add(module)
        path = source(module)
        archived = module in ARCHIVED_ANALYTIC_ROOTS or (archived_parent and module.startswith("Zeta23."))
        if archived or any(path.is_relative_to(directory) for directory in DIRS):
            body = (stage / path).read_text()
            for line in re.findall(r"^(?:(?:public|private) )?import\s+([^\n]+)", body, re.M):
                for dep in line.partition("--")[0].split():
                    if dep.startswith(("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")):
                        visit(dep, archived)
            direct.append(module)
        else:
            retained.append(module)
        visiting.remove(module)
        seen.add(module)

    visit(target)
    return retained, direct


def build_long(stage, out, target):
    # One Lake graph for all retained imports avoids repeatedly scheduling
    # the same large dependency cones and replaying their diagnostics.
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    retained, direct = long_build_plan(stage, target)
    require(retained and direct[-1] == target, "incomplete long paper build plan")
    objects = stage / ".lake/build/lib/lean"
    batch = ["lake", "build", *retained]
    save(out / "long-build-plan.json", {"retained_command": batch, "direct_modules": direct,
                                       "profile": profile})
    run(stage, out, "retained-long", batch)
    for module in retained:
        require((objects / source(module).with_suffix(".olean")).is_file(), "missing Lake object: " + module)
    for module in direct:
        path = source(module).as_posix()
        obj = objects / source(module).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(stage, out, "module-" + module, ["lake", "env", "lean",
            *direct_elaboration_args(path, profile), "-o", str(obj), path])
        require(obj.is_file(), "missing direct object: " + module)


def qualify(group, stage, out, *, base=BASE, modules=None, endpoints=None, dependencies=None,
            source_receipt=None):
    groups = MODULES[group] if modules is None else modules
    frozen = FROZEN[group] if endpoints is None else endpoints
    cuts = CUTS[group] if dependencies is None else dependencies
    out.mkdir(parents=True, exist_ok=True)
    head = identity()
    git("merge-base", "--is-ancestor", base, head["head"])
    original_receipt = out.parent / "s3-source.json"
    if source_receipt is None:
        inventory = json.loads(original_receipt.read_bytes())
        overlay_receipt = {}
    else:
        require(group == "weighted", "stage-only paper overlay applies only to the weighted scope")
        from paper_stage_compatibility import exercise
        inventory, binding = exercise(original_receipt, source_receipt, head)
        overlay_receipt = {"source_compatibility": binding}
    require(inventory["head"] == head["head"] and inventory["sources"] == tracked_inventory(stage),
            "staged source differs from the recorded head")
    require(not any((stage / ".lake/build").rglob("*.olean")), "inherited project objects")
    compiler = toolchain(stage, out)
    from retained_stage import restore
    restore(stage, out, "paper", group)
    for _, _, _, mods in frozen:
        for module in mods:
            path = source(module)
            require((stage / path).read_bytes() == git("show", f"{base}:{path.as_posix()}"),
                    f"frozen interface changed: {module}")
    driver_mod = CONT+"PaperQualificationImports"
    driver = stage / source(driver_mod)
    require(not driver.exists(), "staging driver already exists")
    driver.write_text("".join(f"import {m}\n" for m in sorted(groups)))
    try:
        if group == "long":
            build_long(stage, out, driver_mod)
        else:
            from compact_preflight import ROW, SELECTOR
            early = {"weighted": [ROW], "rebasing": [SELECTOR]}.get(group, ())
            build_module(stage, out, driver_mod, preflight=early)
    finally:
        driver.unlink()
    roots = []
    for module, names in groups.items():
        path = source(module)
        require((stage / path).read_bytes() == git("show", f'{head["head"]}:{path.as_posix()}'),
                f"staged implementation differs: {module}")
        for name in names:
            prefix = module if module == CONT+"M48ServedFixture" else module.rsplit(".", 1)[0]
            roots.append(name if "." in name else prefix+"."+name)
    imports = "".join(f"import {m}\n" for m in sorted(groups))
    probe = out / "PaperProofs.lean"
    exact = exact_type_probe(frozen)
    probe.write_text("import Lean\n"+imports+exact+"set_option pp.universes false\n" +
                     "".join(f"#print axioms {n}\n" for n in roots))
    log = run(stage, out, "exact-types-and-axioms", ["lake", "env", "lean", str(probe)]).read_text()
    axioms = {n:parse_axiom_report(n, log) for n in roots}
    require(log.count(MARKER) == len(frozen) and all(v is not None for v in axioms.values()),
            "missing type comparison or impermissible axiom")
    require(inventory["sources"] == tracked_inventory(stage), "source drift after compilation")
    if source_receipt is not None:
        require(exercise(original_receipt, source_receipt, head) == (inventory, binding),
                "effective weighted paper source receipt changed")
    dependency_digest = check_dependencies(stage, out, cuts, imports)
    save(out / "stock.json", {**head, "compiler":compiler, "baseline":base, "group":group,
        **overlay_receipt,
        "axioms":axioms, "dependency_cut_sha256":dependency_digest, "objects":{m:sha256(stage/".lake/build/lib/lean"/source(m).with_suffix(".olean"))
                                    for m in groups}})
    if not frozen:
        return
    prefix = run(stage,out,"lean-prefix",["lean","--print-prefix"]).read_text().strip()
    os.environ["PATH"] = str(Path(prefix)/"bin")+os.pathsep+os.environ["PATH"]
    os.environ["COMPARATOR_BWRAP"] = "/usr/bin/bwrap"
    run(stage,out,"checker-preflight",["bash",str(REPO/"verification/opica-native-terminal/checker-preflight.sh"),
                                      str(out/"checker-preflight")])
    names = ["paper_checked_"+alias for alias, _, _, _ in frozen]
    config = out/"comparator.json"
    save(config, {"challenge_module":"PaperChallenge", "solution_module":"PaperSolution",
                  "theorem_names":names, "permitted_axioms":sorted(AXIOMS), "enable_nanoda":True})
    base_imports = {m for _, _, _, mods in frozen for m in mods}
    exports = {}
    with tempfile.TemporaryDirectory(prefix="paper-exports-",dir=stage.parent) as temp:
        work = Path(temp)
        for mod in ("PaperChallenge","PaperSolution"):
            reference = mod == "PaperChallenge"
            # Only the independent comparator challenge may contain placeholders.
            decls = [f"theorem {name} : {typ} := " + ("by sorry" if reference else "@"+root)
                     for name, (_,root,typ,_) in zip(names,frozen,strict=True)]
            exports[mod] = export_module(stage,out,work,mod,base_imports if reference else base_imports|set(groups),
                                         decls,names)
        log = run(stage,out,"compare",["lake","comparator","--config",str(config),
                  "--challenge-from-export="+str(work/"PaperChallenge.ndjson"),
                  "--solution-from-export="+str(work/"PaperSolution.ndjson")])
        check_markers(log.read_text())
    save(out/"alternate.json",{**head,"group":group,"exports":exports,"stock_sha256":sha256(out/"stock.json"),
                               **overlay_receipt,
                               "nanoda_accepted":True,"lean_kernel_accepted":True})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("group", choices=MODULES)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    qualify(args.group,args.stage.resolve(),args.out.resolve())
