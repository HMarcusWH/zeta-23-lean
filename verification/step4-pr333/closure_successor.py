"""Export and verify the complete closures of registered Step 4 proof roots."""

import hashlib
import json
from pathlib import Path

from m36_policy import require


HERE = Path(__file__).resolve().parent
CHANNELS = ("type_refs", "value_refs", "structural_refs", "instance_refs")
KINDS = {"AXIOM", "DEFINITION", "THEOREM", "OPAQUE", "QUOTIENT", "INDUCTIVE", "CONSTRUCTOR", "RECURSOR"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STANDARD = {"Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq", "Plausible",
            "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli", "Lake"}
PREFIX = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
M49_MODULE = PREFIX + "M49Budget"
M49_ROOTS = [(PREFIX + name, M49_MODULE) for name in ("m49_budget_eleven_half", "m49_scalar_cancel")]
GWIN02_PREFIX = "Zeta23.Step4Compression.Analytic.GWIN."
GWIN02_MODULE = GWIN02_PREFIX + "GammaMoments"
GWIN02_ROOTS = [(GWIN02_PREFIX + "gamma_weight_normalization", GWIN02_MODULE)]
SLACK_PREFIX = "Zeta23Arithmetic.Research.Step4Compression.S34Slack."
SLACK_MODULE = SLACK_PREFIX + "RelaxedScaleBalance"
SLACK_ROOTS = [(SLACK_PREFIX + "remainder_bound_of_power_slack_budget", SLACK_MODULE)]
NATIVE_PREFIX = "Zeta23.Step4Compression.Native.S5."
NATIVE_SOURCE_MODULE = NATIVE_PREFIX + "SourceIdentity"
NATIVE_SOURCE_ROOTS = [(NATIVE_PREFIX + name, NATIVE_SOURCE_MODULE)
                       for name in ("native_displacement_eq_terminal", "native_prime_coefficient_eq")]


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def outputs(graph, roots=M49_ROOTS, native_source_joins=False, *, additional_project_modules=()):
    """Reject wrong origins, extra or missing records, and any open edge."""
    project_modules = {origin for _, origin in roots} | set(additional_project_modules)
    nodes = {}
    edges = dict.fromkeys(CHANNELS, 0)
    with graph.open(encoding="utf-8") as f:
        for line in f:
            row = json.loads(line)
            if "schema" in row:
                require(row == {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                                "roots": [list(pair) for pair in roots]}, "closure denominator or roots differ")
                require(not f.read(1), "records follow the closure terminator")
                break
            name, origin = row["name"], row["module"]
            require(name and name not in nodes, f"missing or duplicate closure declaration {name}")
            require(row["kind"] in KINDS, f"unknown declaration kind {name}")
            require(row["kind"] != "AXIOM" or name in AXIOMS, f"unapproved closure axiom {name}")
            allowed_project = origin.startswith("Zeta23.") if native_source_joins else origin in project_modules
            require(allowed_project or origin.split(".", 1)[0] in STANDARD,
                    f"unapproved closure origin {origin}: {name}")
            for channel in CHANNELS:
                refs = row[channel]
                require(isinstance(refs, list) and all(isinstance(n, str) and n for n in refs)
                        and refs == sorted(set(refs)), f"invalid {channel}: {name}")
                edges[channel] += len(refs)
            regular = set(row["type_refs"]) | set(row["value_refs"]) | set(row["structural_refs"])
            require(set(row["instance_refs"]) <= regular, f"instance references outside expression closure {name}")
            nodes[name] = (origin, row["kind"], regular)
        else:
            require(False, "missing closure terminator")

    reached = set()
    root_receipts = []
    for root, expected_module in roots:
        require(root in nodes and nodes[root][:2] == (expected_module, "THEOREM"), f"wrong root or origin {root}")
        scope = set()
        pending = [root]
        while pending:
            name = pending.pop()
            if name in scope:
                continue
            require(name in nodes, f"open dependency edge to {name}")
            scope.add(name)
            pending.extend(nodes[name][2] - scope)
        reached.update(scope)
        root_receipts.append({"name": root, "module": expected_module, "declarations": len(scope)})
    require(len(reached) == len(nodes), "closure contains unrequested declarations")
    return {"declarations": len(nodes), "closure_sha256": sha256(graph),
            "edges": edges, "roots": root_receipts,
            "project_declarations": sorted(name for name, (origin, _, _) in nodes.items()
                                           if origin.split(".", 1)[0] in {"Zeta23", "Zeta23Arithmetic"})}


def audit_m49(stage, out, roots, logrun):
    return audit_scope(stage, out, roots, logrun, M49_MODULE, M49_ROOTS)


def audit_gwin02(stage, out, roots, logrun):
    return audit_scope(stage, out, roots, logrun, GWIN02_MODULE, GWIN02_ROOTS)


def audit_slack_budget(stage, out, roots, logrun):
    slack_roots = [root for root in roots if root.get("unit_id") == "S34S.01"]
    return audit_scope(stage, out, slack_roots, logrun, SLACK_MODULE, SLACK_ROOTS)


def audit_native_source_joins(stage, out, roots, logrun):
    return audit_scope(stage, out, roots, logrun, NATIVE_SOURCE_MODULE, NATIVE_SOURCE_ROOTS,
                       native_source_joins=True)


def audit_scope(stage, out, roots, logrun, source_module, registered_roots, native_source_joins=False,
                *, additional_project_modules=(), exclude_arithmetic_rh=False):
    """Use isolated audit objects so replay source inventory stays unchanged."""
    named_roots = sorted((root["root"], module(root["file"])) for root in roots)
    require(named_roots == registered_roots, "unexpected closure audit root population")
    objects = out / "closure-audit-objects"
    objects.mkdir()
    source = HERE / "Step4Closure.lean"
    obj = objects / "Step4Closure.olean"
    require(logrun(["lake", "env", "lean", f"--root={HERE}", "-o", str(obj), str(source)], "closure-audit-build"),
            "dependency extractor did not compile")
    driver = out / "ClosureAudit.lean"
    graph = out / "dependency-closure.jsonl"
    driver.write_text(
        f"import Step4Closure\nimport {source_module}\n"
        + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
        + "  Step4Closure.exportClosure #[\n"
        + ",\n".join(f"    (`{name}, `{origin})" for name, origin in named_roots)
        + f"\n  ] {json.dumps(str(graph), ensure_ascii=False)}"
        + (" false true\n" if exclude_arithmetic_rh else (" true\n" if native_source_joins else "\n")), encoding="utf-8")
    require(logrun(["lake", "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$2" "$3"',
                    "_", str(objects), f"--root={out}", str(driver)], "closure-audit"), "compiler dependency export failed")
    receipt = outputs(graph, registered_roots, native_source_joins, additional_project_modules=additional_project_modules)
    module_path = source_module.replace(".", "/")
    receipt["module_object_sha256"] = sha256(
        stage / ".lake/build/lib/lean" / (module_path + ".olean"))
    receipt["extractor_source_sha256"] = sha256(source)
    receipt["compiler_log_sha256"] = sha256(out / "lean-version.log")
    receipt["candidate_source_sha256"] = sha256(stage / (module_path + ".lean"))
    receipt["stage_inventory_sha256"] = sha256(out / "stage-inventory.json")
    return receipt
