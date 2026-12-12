#!/usr/bin/env python3
"""Enforce the existing narrow S3 policy after the unchanged R2 graph auditor.

This adds per-root exclusions/requirements and exact intermediate origins. It
does not replace stock comparison, exporter authentication, kernel checking,
repeat, alternate checking, or independent dependency rebuilding.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = "9f62bf89b4e86adcdfea155c2322859bed000bdd"
BASE_TREE = "5065d9c3573765299fa37fc03ae72edc8f6b9a4d"
POLICY_SHA256 = "87fa8c5c17e14a04e08678de1371cb4c988d2e918a4ac2eb1814633c915a0998"
POLICY_RECORD_SHA256 = "98e083c464903cf5ad953215d0ee7d0838b52654ea3236a4217b0904177e0590"
QUALIFIER_REL = "verification/step4-pr333/r2-integration-20261210/qualify.py"
QUALIFIER_SHA256 = "b5ec797ad55fa7a1848ff9b6a32e32e7f0380851632b998af1dd0d5d0d9d04c7"
CLOSURE_REL = "verification/step4-pr333/closure_successor.py"
CLOSURE_SHA256 = "de9831ea66c96485b39fbeaefe3709780d0812b0de689af8a9683bc97bdddd1a"
CHANNELS = ("type_refs", "value_refs", "structural_refs", "instance_refs")
SOURCE_MATCH = "Zeta23Arithmetic.Research.Step4Compression.S3.SourceMatch"
# An exact reviewed repair, not an extensible caller-controlled override list.
SOURCE_MATCH_REPAIR = {
    "module": SOURCE_MATCH,
    "path": SOURCE_MATCH.replace(".", "/") + ".lean",
    "assigned_blob": "b59f1487277b258bc1f2b930e3423056c3ede86c",
    "source_commit": "1f3bfd3f0fda16b60a06c963c0002462a2364fa6",
    "blob": "a3e9a3409a29fd479a515f9165fd48e964227f3f",
    "sha256": "910bac06a8d6a65105671dd0a95dbbe864d0e3666c9c7acbc9a482881121c473",
    "bytes": 4329,
}
M35_RECEIVER = "Zeta23Arithmetic.Research.Step4Compression.Continuation.M35IsotypicReceiver"
M35_PAPER_REPAIR = {
    "module": M35_RECEIVER,
    "path": M35_RECEIVER.replace(".", "/") + ".lean",
    "assigned_blob": "1543892fce242578f2d010c118678ba981c52baa",
    "blob": "e23fc4e6908fb880172ae89679060c1645908721",
    "sha256": "480f719ab6b7698f0fb70fc455e7050a01eb52c7025352239423edba51b0c6bc",
    "bytes": 4174,
}
M35_PAPER_COMMIT = "092375a6c10a3b65375bf109c62b4daa282418ff"
M35_TRACE_PARENT = "99868b101f229caae4bf362667a40818163ebdc4"
M35_TRACE_COMMIT = "fb063317f24ed9e21a477970c681210d6463cc63"
M35_RECEIVER_REPAIR = {
    **M35_PAPER_REPAIR,
    "blob": "b5333b788fee7e4d6a39840da844dd1f23261dad",
    "sha256": "58867e6d81e35a90e01bc532e51792e0a9cce0e62d4367ff385c203eacd046fe",
    "bytes": 4220,
}
M35_REVIEW = "verification/step4-pr333/r3-successor-source/PAPER_FAILURE_EVIDENCE.json"
M35_REVIEW_BLOB = "b7ade8467cd62e49fa207b00ee8e2d0b156980cc"
M35_REVIEW_SHA256 = "914f7a11fa365d69a1357894a922cac202d05afe1b4dba35d73b7547ea591c39"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "S3_NARROW_DUPLICATE_JSON_KEY: " + key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique_object)


def require_policy_identity(policy):
    canonical = json.dumps(policy, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    require(sha_bytes(canonical) == POLICY_RECORD_SHA256,
            "S3_NARROW_POLICY_IDENTITY: decoded policy was modified")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def exact_commit(repo, commit):
    require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit),
            "S3_NARROW_SOURCE_COMMIT: expected exact 40-character commit")
    require(git(repo, "rev-parse", commit + "^{commit}").decode().strip() == commit,
            "S3_NARROW_SOURCE_COMMIT: object is not the named commit")


def read_policy(path=HERE / "S3_NARROW_POLICY.json"):
    path = Path(path)
    require(sha(path) == POLICY_SHA256, "S3_NARROW_POLICY_IDENTITY: policy bytes changed")
    policy = read_json(path)
    require_policy_identity(policy)
    require(policy["assigned_source_commit"] == BASE and policy["assigned_source_tree"] == BASE_TREE,
            "S3_NARROW_POLICY_BASE: wrong assigned base/tree")
    require(len(policy["origin_bindings"]) == 87, "S3_NARROW_BINDING_CENSUS: expected 87")
    profiles = policy["per_root"] + policy["conditional_retained_profiles"]
    require(len(profiles) == 25 and len(policy["conditional_retained_profiles"]) == 2,
            "S3_NARROW_PROFILE_CENSUS: expected 23 strict and 2 conditional profiles")
    require(len({p["id"] for p in profiles}) == len({p["root"] for p in profiles}) == 25,
            "S3_NARROW_PROFILE_CENSUS: duplicate profile id/root")
    for profile in profiles:
        required = set(profile["requires"])
        for group in profile.get("requires_groups", []):
            required.update(policy["required_groups"][group])
        forbidden = set()
        for group in profile["forbidden_sets"]:
            forbidden.update(policy["forbidden_sets"][group])
        require(sorted(required) == profile["expanded_required_reachable_declarations"],
                "S3_NARROW_REQUIRED_EXPANSION: " + profile["id"])
        require(sorted(forbidden) == profile["expanded_forbidden_declarations"],
                "S3_NARROW_FORBIDDEN_EXPANSION: " + profile["id"])
        require(required <= policy["origin_bindings"].keys() and profile["root"] in policy["origin_bindings"],
                "S3_NARROW_UNBOUND_DECLARATION: " + profile["id"])
        require(not required.intersection(forbidden) and profile["root"] not in forbidden,
                "S3_NARROW_POLICY_COLLISION: " + profile["id"])
    return policy


def load_existing_gate(repo):
    repo = Path(repo)
    require(sha(repo / QUALIFIER_REL) == QUALIFIER_SHA256,
            "S3_NARROW_QUALIFIER_IDENTITY: unchanged R2 auditor required")
    require(sha(repo / CLOSURE_REL) == CLOSURE_SHA256,
            "S3_NARROW_CLOSURE_IDENTITY: unchanged graph vocabulary required")
    spec = importlib.util.spec_from_file_location("r3_s3_original_r2_qualify", repo / QUALIFIER_REL)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    require(tuple(gate.CHANNELS) == CHANNELS, "S3_NARROW_CHANNELS: existing graph channels changed")
    return gate


def source_revisions(path):
    if path is None:
        return {}, None
    document = read_json(path)
    require(set(document) == {"schema", "assigned_source_commit", "revisions"},
            "S3_NARROW_SOURCE_REVISION: unexpected receipt fields")
    require(document["schema"] == "S3_NARROW_SOURCE_REVISIONS_V1" and document["assigned_source_commit"] == BASE,
            "S3_NARROW_SOURCE_REVISION: wrong receipt schema/base")
    require(document["revisions"] in ([], [SOURCE_MATCH_REPAIR]),
            "S3_NARROW_SOURCE_REVISION: only the exact reviewed SourceMatch repair is allowed")
    return {entry["module"]: entry for entry in document["revisions"]}, sha(path)


def reviewed_receiver_revision(repo, source_head):
    """Bind the fixed paper repair through the exact review in the requested Git tree."""
    entry = f"100644 blob {M35_REVIEW_BLOB}\t{M35_REVIEW}\n".encode()
    require(git(repo, "ls-tree", source_head, "--", M35_REVIEW) == entry,
            "S3_NARROW_M35_REVIEW: exact committed repair evidence required")
    raw = git(repo, "show", source_head + ":" + M35_REVIEW)
    review_file = repo / M35_REVIEW
    require(sha_bytes(raw) == M35_REVIEW_SHA256 and not review_file.is_symlink() and review_file.read_bytes() == raw,
            "S3_NARROW_M35_REVIEW: wrong repair evidence bytes")
    record = json.loads(raw, object_pairs_hook=unique_object)
    repair = M35_PAPER_REPAIR
    matches = [row for row in record["failures"] if row["source_path"] == repair["path"]]
    require(record["schema"] == "ZETA23_PR333_PAPER_EXACT_SOURCE_FAILURES_V1"
            and record["proof_acceptance"] is False and len(matches) == 1
            and matches[0]["published_preimage_git_blob"] == repair["assigned_blob"]
            and matches[0]["candidate_postimage_git_blob"] == repair["blob"],
            "S3_NARROW_M35_REVIEW: repair evidence is outside the reviewed transition")
    # The original paper receipt ends at the first repair. Authenticate the
    # trace normalization separately, including the exact failed source.
    def read(*args):
        return git(repo, "--no-replace-objects", *args).decode().strip()

    path = repair["path"]
    require(read("rev-parse", M35_PAPER_COMMIT + "^1:" + path) == repair["assigned_blob"]
            and read("rev-parse", M35_PAPER_COMMIT + ":" + path) == repair["blob"]
            and read("merge-base", M35_PAPER_COMMIT, M35_TRACE_PARENT) == M35_PAPER_COMMIT
            and read("rev-parse", M35_TRACE_PARENT + ":" + path) == repair["blob"]
            and read("show", "-s", "--format=%P", M35_TRACE_COMMIT) == M35_TRACE_PARENT
            and read("diff", "--name-only", M35_TRACE_PARENT, M35_TRACE_COMMIT) == path
            and read("rev-parse", M35_TRACE_COMMIT + ":" + path) == M35_RECEIVER_REPAIR["blob"]
            and read("merge-base", M35_TRACE_COMMIT, source_head) == M35_TRACE_COMMIT,
            "S3_NARROW_M35_REVIEW: trace normalization lacks reviewed history")
    revision = {**M35_RECEIVER_REPAIR, "source_commit": source_head}
    evidence = {"path": M35_REVIEW, "blob": M35_REVIEW_BLOB, "sha256": M35_REVIEW_SHA256,
                "paper_commit": M35_PAPER_COMMIT, "paper_postimage": repair["blob"],
                "trace_parent": M35_TRACE_PARENT, "trace_commit": M35_TRACE_COMMIT,
                "trace_postimage": revision["blob"],
                "proof_acceptance": False}
    return revision, evidence


def authenticate_policy_sources(repo, source_head, policy, revisions_path=None):
    """Authenticate all 87 bindings, regardless of the graph's selected roots.

Git identities bind historical and effective bytes. Current source files must
also match the requested HEAD; stock/stage/object authentication stays with q.
"""
    repo = Path(repo).resolve()
    require_policy_identity(policy)
    exact_commit(repo, source_head)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == source_head,
            "S3_NARROW_SOURCE_HEAD: requested head is not checkout HEAD")
    require(git(repo, "rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
            "S3_NARROW_ASSIGNED_TREE: assigned tree mismatch")
    ancestry = subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", BASE, source_head],
                              capture_output=True)
    require(ancestry.returncode == 0, "S3_NARROW_SOURCE_ANCESTRY: assigned base is not an ancestor")
    revisions, revisions_sha = source_revisions(revisions_path)
    receiver_review = None
    modules, records, used_revisions = {}, {}, set()
    require(len(policy["origin_bindings"]) == 87, "S3_NARROW_BINDING_CENSUS: authenticate all 87 bindings")
    for name, binding in sorted(policy["origin_bindings"].items()):
        module, path = binding["module"], binding["path"]
        require(path == module.replace(".", "/") + ".lean" and binding["source_commit"] == BASE,
                "S3_NARROW_SOURCE_PATH: " + name)
        if module not in modules:
            assigned = git(repo, "show", BASE + ":" + path)
            assigned_blob = git(repo, "rev-parse", BASE + ":" + path).decode().strip()
            current = git(repo, "show", source_head + ":" + path)
            current_blob = git(repo, "rev-parse", source_head + ":" + path).decode().strip()
            current_source_commit = BASE
            if current != assigned:
                if module == M35_RECEIVER:
                    require(current_blob == M35_RECEIVER_REPAIR["blob"], "S3_NARROW_SOURCE_REVISION_BYTES: " + module)
                    revisions[module], receiver_review = reviewed_receiver_revision(repo, source_head)
                require(module in revisions, "S3_NARROW_UNREVIEWED_SOURCE_CHANGE: " + module)
                revision = revisions[module]
                require(revision["assigned_blob"] == assigned_blob,
                        "S3_NARROW_SOURCE_REVISION: wrong previous source blob")
                exact_commit(repo, revision["source_commit"])
                repair = git(repo, "show", revision["source_commit"] + ":" + path)
                repair_blob = git(repo, "rev-parse", revision["source_commit"] + ":" + path).decode().strip()
                require(current == repair and current_blob == repair_blob == revision["blob"]
                        and sha_bytes(current) == revision["sha256"] and len(current) == revision["bytes"],
                        "S3_NARROW_SOURCE_REVISION_BYTES: " + module)
                current_source_commit = revision["source_commit"]
                used_revisions.add(module)
            require((repo / path).read_bytes() == current,
                    "S3_NARROW_WORKTREE_SOURCE: source differs from requested HEAD: " + module)
            modules[module] = {
                "module": module, "path": path,
                "assigned_blob": assigned_blob, "assigned_sha256": sha_bytes(assigned), "assigned_bytes": len(assigned),
                "source_commit": current_source_commit, "blob": current_blob,
                "sha256": sha_bytes(current), "bytes": len(current),
            }
        record = modules[module]
        require(binding["blob"] == record["assigned_blob"]
                and binding["sha256"] == record["assigned_sha256"] and binding["bytes"] == record["assigned_bytes"],
                "S3_NARROW_ASSIGNED_BINDING: " + name)
        records[name] = {"name": name, **record}
    require(set(revisions) == used_revisions, "S3_NARROW_UNUSED_SOURCE_REVISION: unnecessary/unapplied revision")
    require(len(records) == 87 and len(modules) == 45,
            "S3_NARROW_SOURCE_CENSUS: expected all 87 declarations in 45 modules")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == source_head,
            "S3_NARROW_SOURCE_HEAD: source head changed during authentication")
    result = {
        "schema": "S3_NARROW_SOURCE_AUTH_V1", "status": "PASS_ALL_87_SOURCE_BINDINGS",
        "policy_sha256": POLICY_SHA256, "assigned_source_commit": BASE,
        "source_head": source_head, "source_tree": git(repo, "rev-parse", source_head + "^{tree}").decode().strip(),
        "source_revisions_sha256": revisions_sha, "binding_count": 87, "module_count": 45,
        "bindings": records, "modules": modules, "proof_acceptance": False,
    }
    if receiver_review is not None:
        result["reviewed_m35_successor_evidence"] = receiver_review
    return result


def profiles_for_roots(policy, roots):
    require_policy_identity(policy)
    profiles = {p["root"]: p for p in policy["per_root"] + policy["conditional_retained_profiles"]}
    require(bool(roots) and len({name for name, _ in roots}) == len(roots),
            "S3_NARROW_ROOT_SELECTION: empty or repeated roots")
    selected = []
    for name, module in roots:
        require(name in profiles, "S3_NARROW_UNREGISTERED_ROOT: " + name)
        require(policy["origin_bindings"][name]["module"] == module,
                "S3_NARROW_ROOT_ORIGIN: " + name)
        selected.append(profiles[name])
    return selected


def audit_narrow_graph(gate, graph, roots, allowed_modules, scope, policy, source_auth, base_policy=None):
    """Reuse q.audit_graph, then enforce requirements separately for each root.

A direct caller gets graph-policy evidence only. The CLI additionally requires
q.verify_closure's existing stock/source/object/exporter/graph receipt chain.
"""
    graph = Path(graph)
    roots = [tuple(pair) for pair in roots]
    selected = profiles_for_roots(policy, roots)
    require(source_auth.get("status") == "PASS_ALL_87_SOURCE_BINDINGS"
            and source_auth.get("policy_sha256") == POLICY_SHA256
            and set(source_auth.get("bindings", {})) == set(policy["origin_bindings"]),
            "S3_NARROW_SOURCE_AUTH_REQUIRED: authenticate all 87 source bindings first")
    before = sha(graph)
    # Keep format/axioms/origins/closed edges/footer/reachability with the
    # original auditor. Do not globalize strict exclusions: a retained
    # conditional root may legitimately use an old long-form theorem.
    base_result = gate.audit_graph(graph, roots, allowed_modules, scope, base_policy)
    require(base_result["sha256"] == before, "S3_NARROW_GRAPH_CHANGED: graph changed during original audit")
    nodes = {}
    with graph.open() as stream:
        for line in stream:
            row = json.loads(line, object_pairs_hook=unique_object)
            if "schema" in row:
                break
            nodes[row["name"]] = (row["module"], set().union(*(row[c] for c in CHANNELS)))
    require(sha(graph) == before, "S3_NARROW_GRAPH_CHANGED: graph changed during narrow read")
    results = []
    for profile in selected:
        root = profile["root"]
        forbidden = set(profile["expanded_forbidden_declarations"])
        reached, pending, checked_origins = set(), [root], {}
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            require(name in nodes, "S3_NARROW_OPEN_EDGE: " + name)
            require(name not in forbidden,
                    "S3_NARROW_FORBIDDEN: " + profile["id"] + " reaches " + name)
            module, refs = nodes[name]
            if name in policy["origin_bindings"]:
                expected_module = policy["origin_bindings"][name]["module"]
                require(module == expected_module,
                        "S3_NARROW_INTERMEDIATE_ORIGIN: " + profile["id"] + " declaration " + name
                        + " expected " + expected_module + " received " + module)
                checked_origins[name] = module
            reached.add(name)
            pending.extend(sorted(refs - reached, reverse=True))
        required = set(profile["expanded_required_reachable_declarations"])
        missing = required - reached
        require(not missing,
                "S3_NARROW_REQUIRED: " + profile["id"] + " missing " + ", ".join(sorted(missing)))
        results.append({"id": profile["id"], "root": root, "role": profile["role"],
            "reachable_declarations": len(reached), "required_reachable_declarations": sorted(required),
            "forbidden_declarations": sorted(forbidden), "checked_bound_origins": checked_origins,
            "status": "PASS_PER_ROOT_REQUIREMENTS_EXCLUSIONS_AND_ORIGINS"})
    return {"schema": "S3_NARROW_GRAPH_POLICY_V1", "status": "PASS_NARROW_GRAPH_POLICY",
        "graph_sha256": before, "policy_sha256": POLICY_SHA256,
        "source_head": source_auth["source_head"], "source_tree": source_auth["source_tree"],
        "authenticated_source_bindings": 87, "authenticated_source_modules": 45,
        "existing_audit": base_result, "profiles": results,
        "graph_authentication": "CALLER_SUPPLIED; CLI enforcement also verifies the existing closure receipt chain",
        "proof_acceptance": False, "independent_supplier_admitted": False,
        "original_unit_discharge": []}


def enforcement_record(repo, head, scope, out, policy_path, revisions_path, stage=None):
    """The actual R2 integration gate. No caller-supplied graph receipt shortcut."""
    require(scope in {"s3-actual", "s3-kernel-rank"}, "S3_NARROW_SCOPE: unsupported R2 scope")
    repo, out = Path(repo), Path(out)
    gate = load_existing_gate(repo)
    policy = read_policy(policy_path)
    stock, registry, rows = gate.verify_closure(repo, head, scope, out, Path(stage) if stage else None)
    source_auth = authenticate_policy_sources(repo, head, policy, revisions_path)
    roots = [(row["root"], row["module"]) for row in rows]
    graph_result = audit_narrow_graph(gate, out / "closure.jsonl", roots,
        stock["project_modules"], scope, policy, source_auth,
        registry["scopes"][scope].get("additional_dependency_policy"))
    base_receipt = read_json(out / "closure.json")
    require(graph_result["graph_sha256"] == base_receipt["sha256"],
            "S3_NARROW_GRAPH_RECEIPT: graph differs from verified existing closure receipt")
    return {
        "schema": "S3_NARROW_ENFORCEMENT_V1", "status": "PASS_AUTHENTICATED_NARROW_DEPENDENCY_GATE",
        "head": head, "tree": source_auth["source_tree"], "scope": scope,
        "policy_sha256": POLICY_SHA256, "adapter_sha256": sha(Path(__file__)),
        "existing_qualifier_sha256": QUALIFIER_SHA256, "existing_graph_vocabulary_sha256": CLOSURE_SHA256,
        "stock_receipt_sha256": sha(out / "stock.json"), "closure_receipt_sha256": sha(out / "closure.json"),
        "source_authentication": source_auth, "narrow_graph_policy": graph_result,
        "existing_stock_and_closure_receipts_verified": True,
        "proof_acceptance": False, "full_qualification": False, "independent_supplier_admitted": False,
        "original_unit_discharge": [],
        "remaining_gates": "fresh/alternate kernels, repeat and independent dependency rebuild remain separate existing gates",
    }


def save_new(path, record):
    with Path(path).open("x") as stream:
        json.dump(record, stream, sort_keys=True, indent=2)
        stream.write("\n")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("authenticate", "enforce", "verify"))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--policy", type=Path, default=HERE / "S3_NARROW_POLICY.json")
    parser.add_argument("--source-revisions", type=Path)
    parser.add_argument("--scope", choices=("s3-actual", "s3-kernel-rank"))
    parser.add_argument("--out", type=Path, help="existing R2 stock/closure qualification directory")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args(argv)
    if args.phase == "authenticate":
        record = authenticate_policy_sources(args.repo, args.head, read_policy(args.policy), args.source_revisions)
        save_new(args.receipt, record)
    else:
        require(args.scope and args.out, "S3_NARROW_CONTEXT: --scope and --out are required")
        record = enforcement_record(args.repo, args.head, args.scope, args.out,
                                    args.policy, args.source_revisions, args.stage)
        if args.phase == "enforce":
            save_new(args.receipt, record)
        else:
            require(read_json(args.receipt) == record, "S3_NARROW_RECEIPT_MISMATCH: enforcement receipt differs")
    print(record["status"])
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
