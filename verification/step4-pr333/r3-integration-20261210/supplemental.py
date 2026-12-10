#!/usr/bin/env python3
"""Route the reviewed R3 comparisons through the existing supplemental phases."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
R2 = HERE.parent / "r2-integration-20261210"
REGISTRY = HERE / "SUPPLEMENTAL_ROOTS.json"
S3 = HERE.parent / "r3-s3-followup-20261210"
REGISTRY_SHA256 = "861cb5ff451f2ef0f5df5b28302223740080d56e3d47b9ecd5e6b67cc7414b3e"
REGISTRY_SCHEMA = "STEP4_R3_SUPPLEMENTAL_ROOTS_V1"
LANE_COUNTS = {"R3-01": 7, "R3-02": 12, "R3-03": 16, "R3-04": 15,
               "R3-05": 17, "R3-06": 9, "R3-07": 8, "R3-08": 6}

sys.path.insert(0, str(R2))
import generate_probes as probes


def validated_registry(record, repo, *, check_files=True):
    probes.require(record.get("schema") == REGISTRY_SCHEMA, "unexpected Round 3 registry schema")
    raw = json.dumps(record, indent=2, ensure_ascii=False).encode() + b"\n"
    probes.require(hashlib.sha256(raw).hexdigest() == REGISTRY_SHA256,
                   "Round 3 registry differs from reviewed content")
    roots, fixtures, scopes = record["roots"], record["fixtures"], record["scopes"]
    probes.require(record["root_count"] == len(roots) == len({row["root"] for row in roots})
                   == len({row["id"] for row in roots}) == 90, "Round 3 comparison census")
    probes.require(probes.Counter(row["lane"] for row in roots) == LANE_COUNTS,
                   "Round 3 lane allocation")
    probes.require(len(fixtures) == len({row["module"] for row in fixtures}) == 37,
                   "Round 3 fixture alias census")
    probes.require(set(scopes) == {row["scope"] for row in roots}, "Round 3 scope census")
    by_path = {fixture["path"]: fixture for fixture in fixtures}
    probes.require(set(by_path) == {row["fixture"] for row in roots}, "Round 3 fixture census")
    for row in roots:
        probes.require(all(probes.NAME.fullmatch(row[field])
                           for field in ("root", "expected", "module", "fixture_module")),
                       "invalid Round 3 declaration/module name")
        probes.require(row["source"] == row["module"].replace(".", "/") + ".lean",
                       "Round 3 source-path mapping differs")
        probes.require(row["fixture_module"] == by_path[row["fixture"]]["module"],
                       "Round 3 fixture-path mapping differs")
        if check_files:
            probes.validate_binding(repo, row["source"], row["source_sha256"], row["source_blob"])
    if check_files:
        donor_aliases = {fixture["donor_module"] for fixture in fixtures}
        for fixture in fixtures:
            data = probes.validate_binding(repo, fixture["path"], fixture["sha256"], fixture["blob"])
            probes.require(not donor_aliases.intersection(probes.source_imports(data.decode())),
                           "fixture needs separately reviewed import routing: " + fixture["path"])
        for comparator in record["comparators"]:
            probes.validate_binding(repo, comparator["path"], comparator["sha256"])
    return record


def registry(repo, scope):
    raw = REGISTRY.read_bytes()
    probes.require(hashlib.sha256(raw).hexdigest() == REGISTRY_SHA256,
                   "Round 3 registry file bytes differ")
    record = validated_registry(json.loads(raw), repo)
    if scope is None:
        return REGISTRY, record, record["roots"]
    probes.require(scope in record["scopes"], "unknown Round 3 scope")
    rows = [row for row in record["roots"] if row["scope"] == scope]
    probes.require([row["id"] for row in rows] == record["scopes"][scope]["root_ids"],
                   "Round 3 scope routing differs")
    return REGISTRY, record, rows


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def route_driver():
    import qualify
    qualify.registry = registry
    return qualify


def per_root_policy(q, graph, rows):
    """Apply the registered requirements to each authenticated root's own cone."""
    nodes = {}
    with graph.open(encoding="utf-8") as stream:
        for line in stream:
            record = json.loads(line)
            if "schema" in record:
                break
            nodes[record["name"]] = (
                record["module"], set().union(*(record[channel] for channel in q.CHANNELS)))
    results = {}
    for row in rows:
        policy = row["dependency_policy"]
        forbidden = set(policy.get("forbidden_exact_additions", []))
        if policy.get("use_existing_analytic_exclusions"):
            forbidden |= q.checks.FORBIDDEN
        forbidden_origins = set(policy.get("forbidden_origins", []))
        required = set(policy.get("required_actual_inputs", []))
        origins = policy.get("required_origins", {})
        seen, pending = set(), [row["root"]]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            origin, dependencies = nodes[current]
            probes.require(current not in forbidden and origin not in forbidden_origins,
                           f"{row['id']} reaches forbidden declaration or origin: {current} ({origin})")
            if current in origins:
                probes.require(origin == origins[current], f"{row['id']} has wrong origin: {current}")
            seen.add(current)
            pending.extend(dependencies - seen)
        probes.require(required <= seen,
                       f"{row['id']} misses required inputs: {sorted(required - seen)}")
        results[row["id"]] = {
            "root": row["root"], "reachable": len(seen), "required_inputs": sorted(required),
            "checked_origins": origins, "forbidden_inputs": sorted(forbidden),
            "forbidden_origins": sorted(forbidden_origins),
        }
    return results


def verify_policy(q, args, evidence, *, stage=None):
    stock, _, rows = q.verify_closure(args.repo, args.head, args.scope, evidence, stage)
    graph = evidence / "closure.jsonl"
    return {
        "schema": "PR333_R3_PER_ROOT_CLOSURE_POLICY_V1", "head": stock["head"], "tree": stock["tree"],
        "registry_sha256": REGISTRY_SHA256, "router_sha256": q.sha(Path(__file__)),
        "graph_sha256": q.sha(graph), "stock_sha256": q.sha(evidence / "stock.json"),
        "closure_sha256": q.sha(evidence / "closure.json"),
        "roots": per_root_policy(q, graph, rows), "proof_acceptance": False,
    }


def check_policy_receipt(q, args, evidence, *, stage=None):
    result = verify_policy(q, args, evidence, stage=stage)
    receipt = json.loads((evidence / "r3-per-root-closure.json").read_bytes())
    probes.require(result == receipt, "Round 3 per-root closure policy receipt changed")
    return result


def fresh_replay(q, args, evidence, *, execute=False):
    """Use the delivered fresh checker command and verifier on a supplemental scope."""
    from types import SimpleNamespace

    helper = load("r3_supplemental_fresh_checker", S3 / "kernel_qualify.py")
    policy = check_policy_receipt(q, args, evidence, stage=args.stage)
    if execute:
        stage = args.stage
    else:
        stage = Path(json.loads((evidence / "stock.json").read_bytes())["stage"])
    runtime = json.loads((evidence / "runtime-receipt.json").read_bytes())
    consumer = "R2Probe.Check" + probes.module_stem(args.scope)
    receipt_path = evidence / "r3-fresh-kernel.json"
    original_evidence = evidence if execute else Path(
        json.loads(receipt_path.read_bytes())["executed_evidence_path"])
    proof_args = SimpleNamespace(stage=stage, evidence=original_evidence, out=evidence)
    binding = {"consumer": consumer}
    command = helper.fresh_argv(proof_args, binding)
    log_path = evidence / "fresh-stock-kernel.command.json"
    toolbin = Path(runtime["installed_root"]).resolve() / "bin"
    if execute:
        with helper.execution_environment(toolbin):
            output = q.Commands(stage, evidence).run("fresh-stock-kernel", command)
            helper.check_fresh_log(output, binding)
        probes.require(check_policy_receipt(q, args, evidence, stage=stage) == policy,
                       "Round 3 staged source or object binding changed during fresh replay")
    log = helper.verify_command(q, proof_args, "fresh-stock-kernel", q.sha(log_path), command)
    helper.check_fresh_log(log, binding)
    receipt = {
        "schema": "PR333_R3_FRESH_KERNEL_V1", "head": policy["head"], "tree": policy["tree"],
        "scope": args.scope, "checker_adapter_sha256": q.sha(S3 / "kernel_qualify.py"),
        "closure_policy_sha256": q.sha(evidence / "r3-per-root-closure.json"),
        "command_sha256": q.sha(log_path), "consumer": consumer,
        "executed_evidence_path": str(original_evidence),
        "status": "PASS_FRESH_STOCK_KERNEL_REPLAY", "proof_acceptance": False,
    }
    if execute:
        q.save(receipt_path, receipt)
    else:
        probes.require(json.loads(receipt_path.read_bytes()) == receipt,
                       "Round 3 fresh kernel receipt changed")


def source_packets(args):
    path, record, _ = registry(args.repo, None)
    generated = probes.generate(record, path, args.repo, args.out, sorted(record["scopes"]))
    probes.require(generated["root_count"] == 90, "generated comparison census")


def run_phase(args):
    _, record, _ = registry(args.repo, args.scope)
    route = record["scopes"][args.scope]["execution_path"]
    probes.require(route == "EXISTING_SUPPLEMENTAL_DRIVER",
                   "the seven S3 roots require the delivered actual7 and kernel qualifier")
    q = route_driver()
    if args.phase == "compare":
        probes.require(args.first and args.second and args.first != args.second,
                       "two distinct existing evidence directories are required")
        for evidence in (args.first, args.second):
            fresh_replay(q, args, evidence)
        args.require_alternate = True
        q.compare(args)
    elif args.phase == "stock":
        probes.require(args.stage and args.source_receipt and args.runtime_receipt and args.repeat,
                       "stock inputs missing")
        q.stock(args)
    elif args.phase == "closure":
        probes.require(args.stage is not None, "closure stage required")
        q.closure(args)
        q.save(args.out / "r3-per-root-closure.json", verify_policy(q, args, args.out, stage=args.stage))
    elif args.phase == "fresh":
        probes.require(args.stage is not None, "fresh kernel stage required")
        fresh_replay(q, args, args.out, execute=True)
    else:
        probes.require(args.stage is not None, "alternate stage required")
        fresh_replay(q, args, args.out)
        q.alternate(args)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("generate", "stock", "closure", "fresh", "alternate", "compare"))
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--head")
    parser.add_argument("--scope")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source-receipt", type=Path)
    parser.add_argument("--runtime-receipt", type=Path)
    parser.add_argument("--repeat", choices=("a", "b"))
    parser.add_argument("--first", type=Path)
    parser.add_argument("--second", type=Path)
    args = parser.parse_args(argv)
    for key in ("repo", "stage", "out", "source_receipt", "runtime_receipt", "first", "second"):
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    probes.require(args.repo == REPO, "run from the authenticated source checkout")
    if args.phase == "generate":
        original = probes.validate_registry
        probes.validate_registry = validated_registry
        try:
            source_packets(args)
        finally:
            probes.validate_registry = original
    else:
        probes.require(args.head and args.scope, "--head and --scope required")
        original = probes.validate_registry
        probes.validate_registry = validated_registry
        try:
            run_phase(args)
        finally:
            probes.validate_registry = original


if __name__ == "__main__":
    main()
