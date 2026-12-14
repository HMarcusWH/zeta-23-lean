"""Check the exact statements, axioms and proof dependencies of the new shared-family roots."""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path

from closure_successor import AXIOMS, CHANNELS, KINDS, sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from replay_successor import direct_elaboration_args, direct_elaboration_profile, tracked_inventory
from s3_execution import CONT, HERE, REPO, build_module, git, run, save


FREEZE = "bd4666e8b03b84e1abdfae028be3b81e22cd7805"
COMPILER = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"

# Each tuple records the declaration, its own implementation module, and the
# independently frozen statement. The five groups have separate fresh stages.
GROUPS = {
    "period": [
        ("Data.trace_period_integral", "PeriodTraceEstimates", "PeriodTraceWitness.Local"),
        ("Data.trace_period_norm", "PeriodTraceEstimates", "PeriodTraceWitness.Arch"),
        ("trace_admissible_generators_span", "PeriodTraceWitness", "PeriodTraceWitness.Span"),
        ("trace_common_period", "PeriodTraceWitness", "PeriodTraceWitness.CommonPeriod"),
        ("taggedSupply_iff_strong_prefix_via_trace", "PeriodTraceWitness", "PeriodTraceWitness.Prefix"),
        ("taggedSupply_iff_normalization_via_trace", "TraceNormalization", "TraceRemainingInputs.Normalization"),
    ],
    "coverage": [
        ("directStrongHalfCoverage", "DirectHalfCoverage", "HalfCoverageSuppliers.Half"),
        ("shared_targets_of_tagged_supply", "SharedCompletionSuppliers", "HalfCoverageSuppliers.FromTagged"),
    ],
    "population": [
        ("twistAvoid_massInf", "FixedPrimePopulation", "FixedPrimePopulation.AvoidanceMass"),
        ("selected_cofinal_of_selected_pointwise", "FixedPrimePopulation", "FixedPrimePopulation.SelectedCofinal"),
        ("population_of_countRich_fixedPrime_error", "FixedPrimePopulation", "FixedPrimePopulation.RichRates"),
        ("population_of_summable_fixedPrime_exceptions", "FixedPrimePopulation", "FixedPrimePopulation.SummableExceptions"),
    ],
    "attributed-completion": [
        ("taggedSupply_via_trace_attributed_prefix", "PeriodTraceAttributedSupply", "PeriodTraceWitness.Supply"),
        ("shared_targets_via_trace_attributed_prefix", "TraceCompletionSuppliers", "HalfCoverageSuppliers.Targets"),
    ],
    "attributed-population": [
        ("fixed_prime_tolerance_via_trace_attributed_prefix", "TraceFixedPrimePopulation", "TraceRemainingInputs.Tolerance"),
        ("population_via_trace_attributed_prefix", "TraceFixedPrimePopulation", "TraceRemainingInputs.Population"),
    ],
}


def fullname(name):
    return name if name.startswith("Data.") else CONT + name


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def fixture(name):
    return "Step4PR333Expected." + name + "Expected"


def roots(group):
    return [(fullname(n), CONT + m, "Step4PR333Expected." + typ)
            for n, m, typ in GROUPS[group]]


OLD_PERIOD = {"Data.endPeriod_le", "Data.exists_mul_endPeriod_mem_embValRing", "Data.crude_rows",
              CONT + "m22_period_generators_attributed_refactor", CONT + "m50_attributed_tagged_supply"}
OLD_HEIGHT = {"Data.finrank_rows_ne_zero", "Data.ramifiedColumns_fill_rows", "Data.enough_forms",
              "Data.heightLe_volume_ratio_sq", "Data.heightLe_liftVolume_ratio", "Data.integral_forms_long"}
DONOR = "Data.m24_short_normalization_attributed"
TRACE = "trace_admissible_generators_span"
SUPPLY = "taggedSupply_via_trace_attributed_prefix"
POSITIVITY_HEIGHT = "Data.s3_heightLe_volume_ratio_sq_of_row_pos"
REQUIRED = {
    "Data.trace_period_integral": ["Data.m55_local_invariant_supply", "Data.m55_actual_trace"],
    "Data.trace_period_norm": ["Data.m55_arch_full_price_of_trace", "Data.m55_actual_trace"],
    TRACE: ["Data.trace_period_integral", "Data.trace_period_norm", "Data.gridPeriod_climb"],
    "trace_common_period": [TRACE],
    "taggedSupply_iff_strong_prefix_via_trace": ["trace_common_period"],
    "taggedSupply_iff_normalization_via_trace": ["taggedSupply_iff_strong_prefix_via_trace",
                                                  "m48_strong_prefix_of_normalization"],
    SUPPLY: [DONOR, "taggedSupply_iff_strong_prefix_via_trace"],
    "directStrongHalfCoverage": ["Data.m42_actual_half80_candidate", "m24_actual_ramified_range"],
    "shared_targets_of_tagged_supply": ["directStrongHalfCoverage", POSITIVITY_HEIGHT],
    "shared_targets_via_trace_attributed_prefix": ["shared_targets_of_tagged_supply", SUPPLY, DONOR],
    "twistAvoid_massInf": ["m26_allowed_massInf"],
    "population_of_countRich_fixedPrime_error": ["selected_cofinal_of_selected_pointwise"],
    "population_of_summable_fixedPrime_exceptions": ["population_of_countRich_fixedPrime_error"],
    "fixed_prime_tolerance_via_trace_attributed_prefix": [SUPPLY, DONOR, "m51_signed_selector_candidate",
                                                         "twelve_remainder_of_tagged_row_pos", POSITIVITY_HEIGHT],
    "population_via_trace_attributed_prefix": ["fixed_prime_tolerance_via_trace_attributed_prefix",
                                               "m50_population_targets", DONOR],
}


def verify_inputs(stage, group):
    head = git("rev-parse", "HEAD").decode().strip()
    git("merge-base", "--is-ancestor", FREEZE, head)
    candidates = [re.escape(name.split(".")[-1]) for rows in GROUPS.values() for name, _, _ in rows]
    expr = (r"(theorem|lemma|def|axiom|opaque)[[:space:]]+([[:alnum:]_.]+\.)?("
            + "|".join(candidates) + r")([[:space:]({:]|$)")
    check = subprocess.run(["git", "-C", REPO, "grep", "-Eq", expr, FREEZE, "--",
                            ":(glob)Zeta23*/**/*.lean"])
    require(check.returncode == 1, "freeze already contains a candidate declaration or git grep failed")
    files = {}
    for row in GROUPS.values():
        for name, module, expected in row:
            path = source(CONT + module).as_posix()
            require(not git("ls-tree", FREEZE, "--", path), f"candidate module already at freeze: {path}")
            require(git("show", f"{head}:{path}") == (stage / path).read_bytes(), f"wrong staged source {path}")
            expected_file = expected.split(".")[0] + "Expected.lean"
            frozen_path = "verification/step4-pr333/expected/" + expected_file
            data = git("show", f"{FREEZE}:{frozen_path}")
            require(data == git("show", f"{head}:{frozen_path}"), f"fixture changed: {frozen_path}")
            if (name, module, expected) in GROUPS[group]:
                files[expected_file.removesuffix("Expected.lean")] = data
    return head, files


def toolchain(stage, out):
    require((stage / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0", "wrong compiler pin")
    version = run(stage, out, "compiler", ["lean", "--version"]).read_text().strip()
    require(COMPILER in version, "compiler commit differs")
    probe = out / "MathlibImport.lean"
    probe.write_text("import Mathlib\n")
    command = ["lake", "env", "lean", str(probe)]
    if subprocess.run(command, cwd=stage).returncode:
        subprocess.run(["lake", "exe", "cache", "get", "Mathlib"], cwd=stage)
        if subprocess.run(command, cwd=stage).returncode:
            run(stage, out, "mathlib-build", ["lake", "build", "+Mathlib"])
            run(stage, out, "mathlib-import", command)
    mathlib = subprocess.check_output(["git", "-C", stage / ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    require(mathlib == MATHLIB, "wrong mathlib commit")
    return version


def stock(stage, out, group, head, files):
    # S3 staging uses the sealed arithmetic source pack and writes this inventory
    # directly from the assembled clean stage. Refuse inherited project oleans.
    original = json.loads((out.parent / "s3-source.json").read_text())
    require(original["head"] == head and original["sources"] == tracked_inventory(stage), "staged source drift")
    require(not any((stage / ".lake/build").rglob("*.olean")), "stale project objects")
    version = toolchain(stage, out)
    fixture_sources = {}
    imports = set()
    for tag, data in files.items():
        path = source(fixture(tag))
        (stage / path).parent.mkdir(parents=True, exist_ok=True)
        require(not (stage / path).exists(), f"unexpected pre-existing fixture: {path}")
        (stage / path).write_bytes(data)
        fixture_sources[path.as_posix()] = sha256(stage / path)
        imports.update(re.findall(r"^import ([\w.]+)$", data.decode(), re.M))
    imports.update(m for _, m, _ in roots(group))
    aggregate = CONT + "QualificationImports"
    driver = stage / source(aggregate)
    require(not driver.exists(), "reserved staging module exists")
    driver.write_text("".join(f"import {mod}\n" for mod in sorted(imports)))
    try:
        build_module(stage, out, aggregate)
    finally:
        driver.unlink()
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    for path in fixture_sources:
        obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(stage, out, "fixture-" + Path(path).stem, ["lake", "env", "lean",
            *direct_elaboration_args(path, profile), "-o", str(obj), path])
    probe = out / "Stock.lean"
    header = {"Lean", *(m for _, m, _ in roots(group)), *(fixture(tag) for tag in files)}
    probe.write_text("".join(f"import {mod}\n" for mod in sorted(header)) + "\n".join(
        f"example : {expected} := @{root}\n" + challenge(root, expected)
        + f"\nset_option pp.universes false\n#print axioms {root}\n" for root, _, expected in roots(group)))
    log = run(stage, out, "exact-types-and-axioms", ["lake", "env", "lean", str(probe)]).read_text()
    axs = {name: parse_axiom_report(name, log) for name, _, _ in roots(group)}
    require(log.count(MARKER) == len(axs) and all(a is not None for a in axs.values()), "stock verification incomplete")
    inventory = {**original["sources"], **fixture_sources}
    require(inventory == tracked_inventory(stage), "source changed while checking")
    objects = {mod: sha256(stage / ".lake/build/lib/lean" / source(mod).with_suffix(".olean"))
               for mod in header - {"Lean"}}
    save(out / "stock.json", {"head": head, "tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
         "freeze": FREEZE, "group": group, "run_id": os.getenv("GITHUB_RUN_ID"),
         "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "compiler": version, "mathlib": MATHLIB,
         "roots": roots(group), "axioms": axs, "object_hashes": objects, "fixture_sources": fixture_sources})


def audit(graph, group):
    nodes = {}
    pairs = [(root, mod) for root, mod, _ in roots(group)]
    with graph.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "schema" in row:
                require(row == {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                                "roots": [list(p) for p in pairs]} and not stream.read(1), "invalid closure footer")
                break
            name = row["name"]
            require(name not in nodes and row["kind"] in KINDS, f"invalid declaration {name}")
            require(row["kind"] != "AXIOM" or name in AXIOMS, f"unexpected axiom {name}")
            require(all(isinstance(row[c], list) and row[c] == sorted(set(row[c])) for c in CHANNELS),
                    f"invalid dependency list: {name}")
            deps = set().union(*(row[c] for c in CHANNELS[:3]))
            require(set(row["instance_refs"]) <= deps, f"unaccounted instance in {name}")
            nodes[name] = (row["module"], row["kind"], deps)
        else:
            raise ValueError("missing closure footer")
    union, result = set(), {}
    blocked = OLD_PERIOD | OLD_HEIGHT | {
        "Data.short_forms", "eventually_primeError_le_rpow", "star_inequality",
        "Zeta23.Step4Compression.Weighted.S2.selected_prime_historical_calibration",
        "Zeta23Arithmetic.Principal.principal_weighted_upper",
    }
    if not group.startswith("attributed-"):
        blocked |= {DONOR, fullname(SUPPLY)}
    for (root, mod), (short, _, _) in zip(pairs, GROUPS[group], strict=True):
        require(root in nodes and nodes[root][:2] == (mod, "THEOREM"), f"wrong root/origin {root}")
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            require(name in nodes and name not in blocked, f"{root} reaches {name}")
            require(not nodes[name][0].startswith("Zeta23.RHReference."), f"archived endpoint through {name}")
            reached.add(name)
            pending.extend(nodes[name][2] - reached)
        required = {fullname(n) for n in REQUIRED.get(short, ())}
        require(required <= reached, f"{root} missing required dependencies: {sorted(required-reached)}")
        result[root] = {"reachable": len(reached), "required": sorted(required)}
        union.update(reached)
    require(len(union) == len(nodes), "unrequested dependencies")
    return {"declarations": len(nodes), "roots": result, "excluded": sorted(blocked), "sha256": sha256(graph)}


def closure(stage, out, group, head, files):
    record = json.loads((out / "stock.json").read_text())
    require(record["head"] == head and record["group"] == group and record["freeze"] == FREEZE, "wrong stock run")
    original = json.loads((out.parent / "s3-source.json").read_text())
    require(tracked_inventory(stage) == {**original["sources"], **record["fixture_sources"]}, "closure source drift")
    for mod, digest in record["object_hashes"].items():
        require(sha256(stage / ".lake/build/lib/lean" / source(mod).with_suffix(".olean")) == digest, "object drift")
    objects = out / "exporter"
    objects.mkdir()
    run(stage, out, "build-exporter", ["lake", "env", "lean", f"--root={HERE}", "-o",
        str(objects / "Step4Closure.olean"), str(HERE / "Step4Closure.lean")])
    driver = out / "ProofPaths.lean"
    graph = out / "proof-paths.jsonl"
    modules = sorted({m for _, m, _ in roots(group)})
    pairs = ",\n".join(f"  (`{n}, `{m})" for n, m, _ in roots(group))
    driver.write_text("import Step4Closure\n" + "".join(f"import {m}\n" for m in modules)
        + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        + f"  Step4Closure.exportClosure #[\n{pairs}\n  ] {json.dumps(str(graph))}\n")
    run(stage, out, "export-proof-paths", ["lake", "env", "bash", "-c",
        'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --tstack=400000 "$2"', "_", str(objects), str(driver)])
    save(out / "closure.json", {"head": head, "freeze": FREEZE, "group": group, **audit(graph, group)})
    run(stage, out, "compress-graph", ["gzip", str(graph)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["stock", "closure"])
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    stage, out = args.stage.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(stage != out and stage not in out.parents, "receipt directory must be outside stage")
    # Failed or retried checks cannot inherit a positive receipt from a prior attempt.
    (out / "closure.json").unlink(missing_ok=True)
    if args.mode == "stock":
        (out / "stock.json").unlink(missing_ok=True)
    head, files = verify_inputs(stage, args.group)
    (stock if args.mode == "stock" else closure)(stage, out, args.group, head, files)
