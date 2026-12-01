"""Require one complete, same-head receipt set for a literal proof route."""

import hashlib
import json
import os
from pathlib import Path
import re
import sys
import uuid


HERE = Path(__file__).resolve().parent
PHASES = ("source", "common", "independent", "alternate")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOTS_FILE = HERE / "ROOTS.json"
ROOT_SPECS = {
    row["declaration"]: row for row in json.loads(ROOTS_FILE.read_bytes())["roots"]
}
SHARED_ROOTS = {
    root for root, row in ROOT_SPECS.items()
    if {"windows", "displacement"} <= set(row["routes"])
}
EDGES = ("type_refs", "value_refs", "structural_refs")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique_fields(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON field")
    return result


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_fields)


def root_contracts():
    data = read(HERE / "ROOT_CONTRACTS_V2.json")
    require(data["schema"] == "NATIVE_THREE_PROOF_ROOT_CONTRACTS_V2", "wrong root contract schema")
    wanted = {r for r, spec in ROOT_SPECS.items() if spec["qualification"] == "mandatory"}
    require(set(data["roots"]) == wanted, "independent mandatory root inventory differs")
    return data["roots"]


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def inventory(directory):
    result = {}
    for path in sorted(directory.rglob("*")):
        require(not path.is_symlink(), "symlink in evidence")
        if path.is_file() and path != directory / "job.json":
            result[path.relative_to(directory).as_posix()] = digest(path)
    return result


def route_spec(route):
    require(route in {"windows", "displacement"}, "unknown literal route")
    return read(HERE / "ROUTES.json")["routes"][route]


def identity(directory, route, head):
    source = directory / "frontier-source.json"
    data = read(source)
    require(data["schema"] == "NATIVE_RATE_TRANSFER_FRONTIER_V1" and data["head"] == head,
            "mismatched effective source")
    return {"route": route, "head": head, "tree": data["tree"],
            "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "source": digest(source), "routes": digest(HERE / "ROUTES.json"),
            "roots": digest(ROOTS_FILE),
            "root_contracts": digest(HERE / "ROOT_CONTRACTS_V2.json"),
            "expected_types": digest(HERE / "ExpectedTypes.lean"),
            "pole_controls": digest(HERE / "PoleDataControls.lean")}


def check_audit(directory, route):
    spec = route_spec(route)
    terminal = spec["terminal"]
    roots = SHARED_ROOTS | {terminal}
    audits = directory / "audit"
    require({p.stem for p in audits.glob("*.json")} == roots, "incorrect root inventory")
    require({p.name.removesuffix(".edges.jsonl") for p in audits.glob("*.edges.jsonl")} == roots,
            "incorrect dependency row inventory")
    contracts = root_contracts()
    for root in sorted(roots):
        data = read(audits / f"{root}.json")
        require(data["schema"] == "NATIVE_THREE_PROOF_AUDIT_V1" and data["root"] == root
                and set(data["axioms"]) <= AXIOMS and data["complete_structural_edges"] is True
                and data["type_expr"], f"invalid theorem audit {root}")
        contract = contracts[root]
        require(data["module"] == contract["module"], "independent root origin differs")
        require(data["exact_rh"] is contract["exact_rh"], "independent root type role differs")
        for field in ("required", "direct", "forbidden"):
            require(isinstance(data[field], list) and set(data[field]) == set(contract[field]),
                    "independent root dependency policy differs: " + field)
        graph = {}
        previous = ""
        with (audits / f"{root}.edges.jsonl").open(encoding="utf-8") as stream:
            for line in stream:
                row = json.loads(line, object_pairs_hook=unique_fields)
                require(set(row) == {"name", "module", *EDGES} and row["module"],
                        f"incomplete dependency row for {root}")
                name = row["name"]
                require(name > previous, f"duplicate or unsorted declaration for {root}")
                previous = name
                for key in EDGES:
                    refs = row[key]
                    require(isinstance(refs, list) and refs == sorted(refs),
                            f"unordered {key} for {name}")
                    if key != "structural_refs":
                        require(len(set(refs)) == len(refs), f"duplicate {key} for {name}")
                graph[name] = row
        require(root in graph and len(graph) == data["count"]
                and graph[root]["module"] == data["module"] == ROOT_SPECS[root]["module"],
                f"incorrect origin or count for {root}")
        require(set(data["required"]) <= graph.keys()
                and set(data["forbidden"]).isdisjoint(graph)
                and set(data["direct"]) <= set(graph[root]["value_refs"]),
                f"audited route dependencies differ for {root}")
        pending, seen = [root], {root}
        while pending:
            name = pending.pop()
            for key in EDGES:
                for child in graph[name][key]:
                    require(child in graph, f"missing dependency {child} for {name}")
                    if child not in seen:
                        seen.add(child)
                        pending.append(child)
        require(seen == graph.keys(), f"extraneous declarations for {root}")
        if root == terminal:
            require(data["exact_rh"] is True and data["type"] == "RiemannHypothesis"
                    and data["module"] == spec["module"]
                    and {spec["consumer"], read(HERE / "ROUTES.json")["shared_literal_supplier"]}
                    <= set(graph[root]["value_refs"]), "terminal type or required direct edges differ")


def check_files(directory, phase, route):
    statuses = (directory / "command-status.log").read_text().splitlines()
    require(statuses and set(statuses) == {"0"}, "failed or absent command")
    if phase != "source":
        require("version 4.35.0," in (directory / "lean-version.log").read_text(),
                "wrong Lean compiler")
        before = (directory / "pins-before.log").read_bytes()
        after = (directory / "pins-after.log").read_bytes()
        require(b"NATIVE_COMMON_PIN_PASS Lean (version 4.35.0," in before and before == after,
                "missing or changed compiler/package pins")
    if phase in {"common", "independent"}:
        require((directory / "stock-kernel.log").stat().st_size > 0, "missing stock check log")
        for fixture in ("expected-types.log", "pole-controls.log"):
            require((directory / fixture).is_file(), "missing mandatory fixture receipt: " + fixture)
        check_audit(directory, route)
    if phase == "independent":
        require((directory / "fresh-kernel.log").stat().st_size > 0, "missing fresh replay log")
    if phase == "alternate":
        require("NATIVE_CHECKER_PREFLIGHT_PASS" in
                (directory / "checker" / "checker-preflight-pass.txt").read_text(),
                "missing comparator sandbox preflight")
        command = f"lake comparator --config native_three_comparator/{route}.json"
        commands = (directory / "commands.log").read_text().splitlines()
        require(sum(command in line for line in commands) == 1, "wrong alternate route command")
        log = (directory / "terminal-comparator.log").read_text()
        check_terminal_comparator(log, route)


def check_terminal_comparator(log, route):
    """Match actual terminal output, not wrapper grep echoes or preflight."""
    route_spec(route)
    solution, theorem = {
        "windows": ("NativeWindowsSolution", "compact_windows_rh"),
        "displacement": ("NativeDisplacementSolution", "compact_displacement_rh"),
    }[route]
    lines = [line.strip() for line in log.splitlines()]
    exports = [i for i, line in enumerate(lines)
               if re.fullmatch(r"Exporting #\[.*\b" + theorem + r"\b.*\] from " + solution, line)]
    require(len(exports) == 1, "missing or substituted terminal export")
    markers = [
        "Running nanoda kernel on solution",
        "nanoda kernel accepts the solution",
        "Running Lean default kernel on solution",
        "Lean default kernel accepts the solution",
        "Your solution is okay!",
        "Exit status: 0",
    ]
    positions = []
    for marker in markers:
        hits = [i for i, line in enumerate(lines) if line == marker]
        require(len(hits) == 1, "missing or duplicate exact terminal comparator result: " + marker)
        positions.append(hits[0])
    require(exports[0] < positions[0] and positions == sorted(positions),
            "terminal comparator results out of order")
    require(not any(re.search(r"kernel rejected the solution|Illegal axiom detected|Exit status: [1-9]", line)
                    for line in lines), "terminal comparator reported rejection")


def receipt(phase, route, directory, head):
    require(phase in PHASES and not (directory / "job.json").exists(), "invalid or reused phase")
    ident = identity(directory, route, head)
    check_files(directory, phase, route)
    write(directory / "job.json", {"schema": "NATIVE_THREE_PROOF_PHASE_V1",
          "phase": phase, **ident, "stage": str(uuid.uuid4()), "result": "PASS",
          "files": inventory(directory)})


def aggregate(route, output, head):
    paths = {role: output / f"native-{route}-{role}" for role in PHASES}
    ident = identity(paths["source"], route, head)
    stages = set()
    for phase, path in paths.items():
        job = read(path / "job.json")
        require(job["schema"] == "NATIVE_THREE_PROOF_PHASE_V1" and job["phase"] == phase
                and job["result"] == "PASS" and job["stage"] not in stages
                and all(job.get(key) == value for key, value in ident.items()),
                "mixed, failed, or reused phase evidence")
        stages.add(job["stage"])
        require(job["files"] == inventory(path) and
                job["files"]["frontier-source.json"] == ident["source"], "artifact source drift")
        check_files(path, phase, route)
    common, independent = paths["common"] / "audit", paths["independent"] / "audit"
    require(inventory(common) == inventory(independent),
            "independent declaration graph or expected type differs")
    write(output / "review-packet.json", {"schema": "NATIVE_THREE_PROOF_REVIEW_V1", **ident,
          "terminal": route_spec(route)["terminal"], "formal_validation": "PASS",
          "project_admission": "PENDING", "phases": {
              phase: digest(path / "job.json") for phase, path in paths.items()}})


if __name__ == "__main__":
    operation, *arguments = sys.argv[1:]
    if operation == "receipt":
        phase, route, path, head = arguments
        receipt(phase, route, Path(path), head)
    elif operation == "aggregate":
        route, path, head = arguments
        aggregate(route, Path(path), head)
    else:
        raise ValueError("unsupported evidence operation")
