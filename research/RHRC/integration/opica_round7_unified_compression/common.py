"""Bounded canonical I/O for the Round 7 audit-only data plane."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
MAX_ROW = 8 * 1024 * 1024
EDGES = ("type_refs", "value_refs", "structural_refs")
AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

def require(ok, message):
    if not ok:
        raise ValueError(message)

def unique_fields(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON fields")
    return obj

def loads(raw):
    return json.loads(raw, object_pairs_hook=unique_fields,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError("nonfinite JSON")))

def load(path):
    return loads(Path(path).read_bytes())

def canonical(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("utf-8")

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()

def write(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(canonical(obj))

def git(*args, repo=REPO):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])

def identity(repo=REPO):
    return {"head": git("rev-parse", "HEAD", repo=repo).decode().strip(),
            "tree": git("rev-parse", "HEAD^{tree}", repo=repo).decode().strip()}

def local(module):
    return any(module == x or module.startswith(x + ".") for x in
               ("Zeta23", "Zeta23Arithmetic", "Zeta23WindowArithmetic"))

def rows(path):
    with Path(path).open("rb") as stream:
        while line := stream.readline(MAX_ROW + 1):
            require(len(line) <= MAX_ROW and line.endswith(b"\n"), "incomplete/oversize JSONL row")
            yield loads(line)

def safe_output(path):
    path = Path(path).resolve()
    require(not path.is_relative_to(REPO), "evidence must be external to checkout")
    path.mkdir(parents=True, exist_ok=False)
    return path

def validate_edges(row, *, compiler=True):
    keys = {"name", "module", *EDGES}
    if compiler:
        keys |= {"kind", "public", "value_complete"}
    require(set(row) == keys and isinstance(row["name"], str) and row["name"]
            and isinstance(row["module"], str) and row["module"], "invalid edge row identity")
    if compiler:
        require(type(row["public"]) is bool and type(row["value_complete"]) is bool,
                "missing visibility or value completeness")
    for key in EDGES:
        xs = row[key]
        require(isinstance(xs, list) and all(isinstance(x, str) and x for x in xs)
                and xs == sorted(xs), "invalid edge channel: " + key)
        if key != "structural_refs":
            require(len(xs) == len(set(xs)), "duplicate expression edge")
    return row
