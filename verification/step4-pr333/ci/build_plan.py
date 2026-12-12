"""Observe two committed input trees. This report never authorizes skipping a job."""

from __future__ import annotations

import argparse
from collections import defaultdict
import io
import json
import re
import subprocess

SCOPE = "research/RHRC/integration/documentation_2026_11_21/SOURCE_SCOPE.json"
CONTRACT = re.compile(r"(?:_SCOPE|/SOURCE_(?:LOCK|POLICY|MANIFEST)|/BUILD_(?:CONTRACT|MANIFEST)|"
                      r"/FILE_CLASSES|/SEMANTIC_CLOSURE_CONFIG|/CONTRACTS)\.json$")
NUMERICAL = re.compile(r"\.github/workflows/rhrc_(?:post\d+|closure_|contact_).*\.ya?ml$")
LEAN_ROOTS = ("Zeta23/", "Zeta23Arithmetic/", "Zeta23WindowArithmetic/", "comparator/")
# Include apparent imports in comments as a conservative overestimate. This
# text graph cannot establish proof dependencies or resolve staged aliases.
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)")


def git(*args: str, data: bytes = b"") -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args], input=data)


def tree(sha: str) -> dict[str, str]:
    if not re.fullmatch("[0-9a-f]{40}", sha) or git("cat-file", "-t", sha) != b"commit\n":
        raise ValueError("expected an exact commit SHA")
    rows = {}
    for entry in git("ls-tree", "-r", "-z", sha).split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            rows[path.decode()] = meta.decode().split()[-1]
    return rows


def module(path: str) -> str:
    return path.removeprefix("comparator/").removesuffix(".lean").replace("/", ".")


def reverse_edges(snapshots):
    # Read each immutable source blob once, including removed modules. Use
    # only object IDs on the batch protocol, so unusual paths stay opaque.
    names = defaultdict(set)
    for snapshot in snapshots:
        for path, oid in snapshot.items():
            if path.endswith(".lean"):
                names[oid].add(module(path))
    data = "".join(oid + "\n" for oid in names).encode()
    stream = io.BytesIO(git("cat-file", "--batch", data=data))
    edges = defaultdict(set)
    for oid, consumers in names.items():
        actual, kind, size = stream.readline().decode().split()
        if actual != oid or kind != "blob":
            raise ValueError("unexpected source object")
        source = stream.read(int(size)).decode()
        if stream.read(1) != b"\n":
            raise ValueError("invalid batch delimiter")
        for line in IMPORT.findall(source):
            for dependency in line.partition("--")[0].split():
                edges[dependency].update(consumers)
    return edges


def closure(seeds, edges):
    affected = set(seeds)
    queue = list(affected)
    while queue:
        for consumer in edges.get(queue.pop(), ()):
            if consumer not in affected:
                queue.append(consumer)
                affected.add(consumer)
    return sorted(affected)


def shared_or_unknown(path):
    if path == "Zeta23.lean" or (path.startswith(LEAN_ROOTS) and path.endswith(".lean")):
        return False
    if path == "README.md" or (path.startswith("docs/") and path.endswith(".md")):
        return False
    return True


def plan(base, head):
    old, new = tree(base), tree(head)
    paths = old.keys() | new.keys()
    # Diff without rename detection or an API file-count limit. Includes
    # mode-only changes, which a comparison of object IDs alone would miss.
    changed = set(git("diff", "--no-ext-diff", "--no-renames", "--name-only", "-z",
                      base, head, "--").decode().split("\0")) - {""}
    broad = sorted(p for p in changed if shared_or_unknown(p))
    seeds = {module(p) for p in changed if p.endswith(".lean")}
    stages = closure(seeds, reverse_edges((old, new))) if seeds else []
    products = defaultdict(set)
    for oid in {old[SCOPE], new[SCOPE]}:
        scope = json.loads(git("cat-file", "blob", oid))
        for path in scope["generated"]:
            family = path.split("/")[2]
            products[family].add(path)
    return {
        "changed_paths": sorted(changed),
        "recommend_full_build": bool(broad),
        "shared_or_unknown_inputs": broad,
        "textual_reverse_closure": stages,
        "source_contract_blobs": {p: {"base": old.get(p), "head": new.get(p)}
                                  for p in sorted(paths) if CONTRACT.search(p)},
        "canonical_products_to_check": {k: sorted(v) for k, v in products.items()} if changed else {},
        "numerical_workflow_candidates": sorted(p for p in paths if NUMERICAL.fullmatch(p))
            if broad or seeds else [],
    }


def observe(base, head):
    result = {"schema": "build-observation-v1", "base": base, "head": head,
              "observation_only": True, "authorized_skips": [], "proof_acceptance": False}
    try:
        result.update(plan(base, head))
    except (OSError, ValueError, KeyError, TypeError, IndexError, subprocess.CalledProcessError) as error:
        result.update(recommend_full_build=True, incomplete_graph=type(error).__name__)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    args = parser.parse_args()
    print(json.dumps(observe(args.base, args.head), indent=2, sort_keys=True))
