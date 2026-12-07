"""Reconstruct the committed compact import population for each proof or fixture."""
from functools import lru_cache
from hashlib import sha256
import json
import re

PROJECT = {"Zeta23", "Zeta23Arithmetic", "Zeta23WindowArithmetic", "Step4PR333Expected"}
IMPORT = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)$")


@lru_cache(maxsize=None)
def read_module(stage, module):
    source = stage / (module.replace(".", "/") + ".lean")
    if source.is_symlink() or not source.is_file():
        raise ValueError(f"missing staged project input {module}")
    return parse_module(source.read_bytes(), module)


def parse_module(data, module):
    imports = []
    depth = 0
    for line in data.decode("utf-8").splitlines():
        code = []
        pos = 0
        while pos < len(line):
            if line.startswith("/-", pos):
                depth += 1
                pos += 2
            elif depth and line.startswith("-/", pos):
                depth -= 1
                pos += 2
            elif not depth and line.startswith("--", pos):
                break
            else:
                if not depth:
                    code.append(line[pos])
                pos += 1
        command = "".join(code).strip()
        if not command or command in {"module", "prelude"}:
            continue
        match = IMPORT.fullmatch(command)
        if not match:
            if re.match(r"^(?:(?:public|private|meta|all)\s+)*import\b", command):
                raise ValueError(f"unrecognized import in {module}: {command}")
            break
        imported = match[1]
        if imported.split(".", 1)[0] in PROJECT:
            imports.append(imported)
    return sha256(data).hexdigest(), imports


def import_cone(stage, origin):
    found = {}
    todo = [origin]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        digest, imports = read_module(stage, name)
        found[name] = digest
        todo.extend(imports)
    return found


def cone_digest(cone):
    encoded = json.dumps(cone, sort_keys=True, separators=(",", ":")).encode()
    return sha256(encoded).hexdigest()
