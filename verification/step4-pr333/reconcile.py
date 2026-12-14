"""S34P.09: compare qualified, complete declaration-closure exports.

This consumes exports; it does not certify their completeness or qualify a
Lean root. The caller must obtain independently authenticated exports with all
four dependency kinds, and pin both file digests outside this program.
"""
import argparse
import hashlib
import json
from pathlib import Path

KINDS = {"type", "value", "structural", "instance"}
CATEGORIES = {"D", "O", "R", "other"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_pinned(path, digest):
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"digest mismatch: {path}")
    return json.loads(raw)


def closure(export, root):
    require(export.get("schema") == "step4-declaration-closure-v1", "schema")
    require(export.get("qualification") == "QUALIFIED_COMPLETE_CLOSURE", "unqualified export")
    require(set(export.get("edge_kinds", [])) == KINDS, "incomplete edge kinds")
    require(export.get("root") == root, "root mismatch")
    require(isinstance(export.get("epoch"), dict), "epoch missing")
    require(all(export["epoch"].get(k) for k in ("lean", "mathlib", "materialization")), "epoch incomplete")
    require(isinstance(export.get("source_commit"), str) and len(export["source_commit"]) == 40, "source commit missing")
    nodes = export.get("declarations", {})
    require(isinstance(nodes, dict) and root in nodes, "root missing")
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        require(name in nodes, f"dangling dependency: {name}")
        item = nodes[name]
        require(item.get("category") in CATEGORIES, f"unclassified dependency: {name}")
        require(isinstance(item.get("digest"), str) and len(item["digest"]) == 64, f"declaration digest missing: {name}")
        edges = item.get("edges", {})
        require(set(edges) == KINDS, f"missing edge kind: {name}")
        for kind in sorted(KINDS):
            require(isinstance(edges[kind], list) and all(isinstance(n, str) for n in edges[kind]), f"invalid edges: {name}/{kind}")
            require(len(edges[kind]) == len(set(edges[kind])), f"duplicate edges: {name}/{kind}")
            todo.extend(edges[kind])
        seen.add(name)
    require(seen == set(nodes), "export contains unrelated declarations")
    return nodes


def reconcile(old, new, old_root, new_root):
    a, b = closure(old, old_root), closure(new, new_root)
    require(old["epoch"] == new["epoch"], "cross-epoch comparison forbidden")
    shared = set(a) & set(b)
    require(all(a[n]["category"] == b[n]["category"] for n in shared), "inconsistent attribution")
    changed = {n for n in shared if a[n]["digest"] != b[n]["digest"] or a[n]["edges"] != b[n]["edges"]}
    retained = shared - changed
    removed, added = set(a) - shared, set(b) - shared
    def by_category(names, nodes):
        return {k: sorted(n for n in names if nodes[n]["category"] == k) for k in sorted(CATEGORIES)}
    return {
        "status": "RECONCILED_SUPPLIED_EXPORTS_NOT_PROOF_AUTHORITY",
        "proof_authority": False,
        "epoch": old["epoch"],
        "old_root": old_root,
        "new_root": new_root,
        "old_source_commit": old["source_commit"],
        "new_source_commit": new["source_commit"],
        "old_count": len(a), "new_count": len(b), "net_reduction": len(a)-len(b),
        "removed": by_category(removed, a), "added": by_category(added, b),
        "retained_unchanged": by_category(retained, b),
        "retained_changed": by_category(changed, b),
        "old_edge_count": {k: sum(len(v["edges"][k]) for v in a.values()) for k in sorted(KINDS)},
        "new_edge_count": {k: sum(len(v["edges"][k]) for v in b.values()) for k in sorted(KINDS)},
        "limitations": "Completeness and qualification must be independently authenticated; no supplier or terminal is admitted.",
    }


def self_test():
    import copy
    def node(category, deps=()):
        return {"category": category, "digest": "a"*64, "edges": {k: list(deps) if k == "value" else [] for k in KINDS}}
    base = {"schema": "step4-declaration-closure-v1", "qualification": "QUALIFIED_COMPLETE_CLOSURE", "edge_kinds": sorted(KINDS),
            "epoch": {"lean": "test", "mathlib": "test", "materialization": "test"}, "source_commit": "a"*40}
    old = dict(base, root="old", declarations={"old": node("other", ["d", "o", "r"]), "d": node("D"), "o": node("O"), "r": node("R")})
    new = dict(base, root="new", declarations={"new": node("other", ["r", "fresh"]), "r": node("R"), "fresh": node("other")})
    receipt = reconcile(old, new, "old", "new")
    require(receipt["net_reduction"] == 1 and receipt["retained_unchanged"]["R"] == ["r"] and receipt["removed"]["D"] == ["d"] and receipt["removed"]["O"] == ["o"] and receipt["added"]["other"] == ["fresh", "new"], "positive reconciliation")
    mutations = [
        lambda x: x.update(qualification="PROVISIONAL"),
        lambda x: x.update(root="wrong"),
        lambda x: x.update(edge_kinds=["value"]),
        lambda x: x["epoch"].update(lean="different"),
        lambda x: x["declarations"].pop("fresh"),
        lambda x: x["declarations"]["fresh"]["edges"].pop("instance"),
        lambda x: x["declarations"]["r"].update(category="O"),
        lambda x: x["declarations"].update(unrelated=node("D")),
        lambda x: x["declarations"]["fresh"]["edges"]["value"].extend(["r", "r"]),
    ]
    for mutate in mutations:
        bad = copy.deepcopy(new)
        mutate(bad)
        try:
            reconcile(old, bad, "old", "new")
        except ValueError:
            continue
        raise ValueError("negative control was not rejected")
    print(json.dumps({"status": "SYNTHETIC_RECONCILER_TEST_PASS", "checks": 1+len(mutations), "proof_authority": False}))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true")
    for arg in ("old", "new", "old-sha256", "new-sha256", "old-root", "new-root"):
        p.add_argument("--"+arg)
    args = p.parse_args()
    if args.self_test:
        self_test()
        return
    require(all(getattr(args, key) for key in ("old", "new", "old_sha256", "new_sha256", "old_root", "new_root")), "both pinned exports and actual roots required")
    old = read_pinned(args.old, args.old_sha256)
    new = read_pinned(args.new, args.new_sha256)
    report = reconcile(old, new, args.old_root, args.new_root)
    report.update(old_export_sha256=args.old_sha256, new_export_sha256=args.new_sha256)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
