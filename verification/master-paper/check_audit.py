"""Validate the emitted declaration closures for the manuscript theorems."""

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory


ROOTS = Path(__file__).with_name("ROOTS.json")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EDGES = ("type_refs", "value_refs", "structural_refs")
RECEIPT_KEYS = {"schema", "root", "module", "type", "type_expr", "axioms", "count",
                "exact_rh", "required", "direct", "forbidden", "complete_structural_edges"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_fields(items):
    fields = dict(items)
    require(len(fields) == len(items), "duplicate JSON object field")
    return fields


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_fields)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def names(values, label, *, multiplicities=False):
    require(isinstance(values, list) and all(isinstance(v, str) and v for v in values)
            and values == sorted(values), f"invalid declaration list: {label}")
    result = set(values)
    require(multiplicities or len(result) == len(values), f"duplicate declaration: {label}")
    return result


def validate(directory, roots):
    expected = {f"{root}{suffix}" for root in roots for suffix in (".json", ".edges.jsonl")}
    entries = list(directory.iterdir())
    require(not directory.is_symlink() and all(path.is_file() and not path.is_symlink() for path in entries)
            and {path.name for path in entries} == expected, "incomplete or extraneous audit inventory")

    result = {}
    for root, spec in roots.items():
        receipt_path = directory / f"{root}.json"
        edges_path = directory / f"{root}.edges.jsonl"
        receipt = read(receipt_path)
        require(set(receipt) == RECEIPT_KEYS and receipt["schema"] == "NATIVE_THREE_PROOF_AUDIT_V1"
                and receipt["root"] == root and receipt["module"] == spec["module"]
                and all(isinstance(receipt[key], str) and receipt[key] for key in ("type", "type_expr"))
                and receipt["complete_structural_edges"] is True
                and receipt["exact_rh"] is spec.get("exact_rh", False), f"wrong root receipt: {root}")
        if receipt["exact_rh"]:
            require(receipt["type"] == "RiemannHypothesis", f"wrong exact stock target: {root}")
        require(names(receipt["axioms"], root) <= AXIOMS, f"extra axiom: {root}")
        required = names(receipt["required"], root)
        direct = names(receipt["direct"], root)
        forbidden = names(receipt["forbidden"], root)

        graph = {}
        previous = ""
        with edges_path.open(encoding="utf-8") as stream:
            for line in stream:
                row = json.loads(line, object_pairs_hook=unique_fields)
                require(set(row) == {"name", "module", *EDGES} and isinstance(row["module"], str)
                        and row["module"], f"incomplete dependency row: {root}")
                name = row["name"]
                require(isinstance(name, str) and previous < name, f"unsorted or duplicate dependency: {root}")
                previous = name
                refs = [names(row[key], name, multiplicities=key == "structural_refs") for key in EDGES]
                if name == root:
                    require(row["module"] == spec["module"] and direct <= refs[1],
                            f"wrong root origin or missing direct dependency: {root}")
                graph[name] = set.union(*refs)

        require(len(graph) == receipt["count"] and root in graph and required <= graph.keys()
                and forbidden.isdisjoint(graph), f"wrong count or dependency policy: {root}")
        seen, pending = {root}, [root]
        while pending:
            name = pending.pop()
            unread = graph[name] - seen
            require(unread <= graph.keys(), f"missing dependency of {name}")
            seen.update(unread)
            pending.extend(unread)
        require(seen == graph.keys(), f"unreachable declarations: {root}")
        result[root] = {"receipt_sha256": digest(receipt_path), "edges_sha256": digest(edges_path)}
    return result


def self_test():
    root, child, module = "Test.root", "Test.child", "TestModule"
    receipt = {"schema": "NATIVE_THREE_PROOF_AUDIT_V1", "root": root, "module": module,
               "type": "True", "type_expr": "fixture", "axioms": [], "count": 2, "exact_rh": False,
               "required": [child], "direct": [child], "forbidden": [], "complete_structural_edges": True}
    child_row = {"name": child, "module": module, "type_refs": [], "value_refs": [], "structural_refs": []}
    root_row = {"name": root, "module": module, "type_refs": [], "value_refs": [child],
                "structural_refs": [child, child]}
    roots = {root: {"module": module}}
    with TemporaryDirectory() as temporary:
        directory = Path(temporary)
        receipt_path = directory / f"{root}.json"
        edges_path = directory / f"{root}.edges.jsonl"

        def populate(current, rows):
            receipt_path.write_text(json.dumps(current), encoding="utf-8")
            edges_path.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")

        populate(receipt, [child_row, root_row])
        require(set(validate(directory, roots)) == {root}, "valid fixture rejected")
        for changed, rows, diagnostic in (
            ({**receipt, "axioms": ["sorryAx"]}, [child_row, root_row], "extra axiom"),
            ({**receipt, "forbidden": [child]}, [child_row, root_row], "dependency policy"),
            (receipt, [child_row, {**root_row, "module": "OtherModule"}], "wrong root origin"),
            (receipt, [child_row, {**root_row, "value_refs": [child, child]}], "duplicate declaration"),
            (receipt, [{**child_row, "value_refs": ["Test.missing"]}, root_row], "missing dependency"),
            ({**receipt, "required": [], "direct": []},
             [child_row, {**root_row, "value_refs": [], "structural_refs": []}], "unreachable declarations"),
        ):
            populate(changed, rows)
            try:
                validate(directory, roots)
            except ValueError as error:
                require(diagnostic in str(error), f"wrong refusal: {error}")
            else:
                raise ValueError(f"accepted invalid fixture: {diagnostic}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?")
    parser.add_argument("--compare", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        print("MASTER_PAPER_AUDIT_CONTROLS_PASS")
        return
    if args.directory is None:
        parser.error("directory is required unless --self-test is given")
    manifest = read(ROOTS)
    roots = {row["declaration"]: row for row in manifest["roots"]}
    require(manifest["schema"] == "MASTER_PAPER_ROOTS_V1"
            and bool(roots) and len(roots) == len(manifest["roots"]), "invalid root manifest")
    result = validate(args.directory, roots)
    if args.compare is not None:
        require(result == validate(args.compare, roots), "independent expected type or declaration closure differs")
    print(json.dumps({"schema": "MASTER_PAPER_AUDIT_INVENTORY_V1", "roots_sha256": digest(ROOTS),
                      "audits": result}, sort_keys=True))


if __name__ == "__main__":
    main()
