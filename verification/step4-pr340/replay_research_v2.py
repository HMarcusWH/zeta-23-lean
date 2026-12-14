#!/usr/bin/env python3
"""Composition V2 replay the exact PR340 finite research commands and retain execution logs.

The original research source and shell scripts remain unchanged. A passing
receipt means the selected finite program completed; it does not certify its
paper's infinite argument or admit a supplier.
"""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

EARLY_ENGINE = "e4eb516643ceeae2cd2cce9cced053bfd22baafe"
LATE_ENGINE = "bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884"
ENGINE_TREES = {EARLY_ENGINE: "82b02b7a02a34cd3ded96a115702ee5976056226",
                LATE_ENGINE: "0b908fb16f0fc7abf34a8dc4731be19ff569334c"}
RESEARCH = "22f55b2e145b5b2c665d023a842163ef700ed67e"
PAYLOAD = "research/step4-local-20261212"
GROUPS = {"advances": 23, "sources": 1, "research": 12, "linkup": 6,
          "local": 8, "transfer": 2, "blocks": 1, "origin": 1}
EARLY_STUDIES = ("enc-filter", "enc-stencil", "enc-products", "enc-ramp",
                 "spectral-jet", "spectral-index", "spectral-pivot", "spectral-events", "spectral-strict")
LATE_STUDIES = ("signed-dual", "fixed-center-descent")
STUDIES = tuple("finite-" + group for group in GROUPS) + EARLY_STUDIES + LATE_STUDIES
SCHEMA = "PR340_FINITE_RESEARCH_REPLAY_V2"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args]).decode().strip()


def engine_for(study):
    require(study in STUDIES, "Unknown research study")
    return EARLY_ENGINE if study in EARLY_STUDIES else LATE_ENGINE if study in LATE_STUDIES else None


def command_for(study, package, engine, output, python=None):
    require(study in STUDIES, "Unknown research study")
    python = sys.executable if python is None else python
    if study.startswith("finite-"):
        return package, [python, "-IB", "check.py", "--group", study.removeprefix("finite-")]
    directory = package / "encabulator"
    if study == "enc-filter":
        return directory, [python, "-B", "filter/run.py", str(engine), str(output / "filter")]
    if study == "enc-stencil":
        return directory, [python, "-IB", "weil/verify_stencil.py", "--repo", str(engine)]
    if study == "enc-products":
        return directory, ["node", "products/checks.mjs", str(engine)]
    if study == "enc-ramp":
        return directory, [python, "-B", "ramp/checks.py", "--analysis", str(engine / "companions/discovery/analysis")]
    directory = package / "spectral"
    if study == "spectral-jet":
        return directory, [python, "-B", "jet/replay.py", str(engine), str(output / "jet")]
    if study == "spectral-index":
        return directory, [python, "-IB", "matrix/check_index.py", "--repo", str(engine)]
    if study == "spectral-pivot":
        return directory, ["node", "cayley/checks.mjs", str(engine)]
    if study == "spectral-events":
        return directory, [python, "-B", "sign/checks.py", "--analysis", str(engine / "companions/discovery/analysis")]
    if study == "spectral-strict":
        return directory / "jet", [python, "-IB", "strict.py", str(engine), str(output / "strict")]
    if study == "signed-dual":
        return package / "dual", ["bash", "replay.sh", str(engine), "--full"]
    if study == "fixed-center-descent":
        return package / "descent", ["bash", "replay.sh", str(engine), "--with-rust"]
    raise ValueError("Unimplemented research study")


def run(repo, study, output, engine):
    repo, output = repo.resolve(), output.resolve()
    require(study in STUDIES and not output.exists()
            and output != repo and repo not in output.parents, "Replay needs a fresh external output")
    require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "Research checkout is not clean")
    expected_engine = engine_for(study)
    if expected_engine is not None:
        require(engine is not None, "Research study needs its exact Encabulator checkout")
        engine = engine.resolve()
        require(engine != repo and repo not in engine.parents and engine not in repo.parents,
                "Encabulator and source directories must be disjoint")
        require(git(engine, "rev-parse", "HEAD") == expected_engine
                and git(engine, "rev-parse", "HEAD^{tree}") == ENGINE_TREES[expected_engine]
                and not git(engine, "status", "--porcelain", "--untracked-files=all"),
                "Encabulator source differs or is dirty")
    else:
        require(engine is None, "Finite parent groups do not take an Encabulator source")
    head, tree = git(repo, "rev-parse", "HEAD"), git(repo, "rev-parse", "HEAD^{tree}")
    git(repo, "merge-base", "--is-ancestor", RESEARCH, head)
    package = repo / PAYLOAD
    output.mkdir(parents=True)
    records = []
    environment = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONOPTIMIZE": "",
                   "LC_ALL": "C.UTF-8"}

    def execute(label, cwd, command):
        path = output / (label + ".log")
        started = datetime.now(timezone.utc).isoformat()
        with path.open("wb") as stream:
            result = subprocess.run(command, cwd=cwd, env=environment, stdout=stream, stderr=subprocess.STDOUT)
        records.append({"label": label, "command": command, "cwd": str(cwd), "started_utc": started,
                        "exit_code": result.returncode, "log": path.name,
                        "sha256": sha256(path.read_bytes()).hexdigest()})
        (output / "commands.json").write_text(json.dumps(records, indent=2, sort_keys=True) + "\n")
        require(result.returncode == 0, "Research replay failed: " + label)
        return path.read_text()

    execute("inventory-before", package, [sys.executable, "-IB", "check.py", "--inventory-only"])
    cwd, command = command_for(study, package, engine, output)
    text = execute("replay", cwd, command)
    if study.startswith("finite-"):
        require(re.search(r"^Programs completed " + str(GROUPS[study.removeprefix("finite-")]) + r"$",
                          text, re.MULTILINE) is not None,
                "Finite-program completion census differs")
    if study == "signed-dual":
        require("PASS finite replay --full" in text, "Signed dual used a partial sample replay")
    if study == "fixed-center-descent":
        require("PASS --with-rust" in text, "Descent omitted its Rust replay")
    execute("inventory-after", package, [sys.executable, "-IB", "check.py", "--inventory-only"])
    require(not git(repo, "status", "--porcelain", "--untracked-files=all")
            and git(repo, "rev-parse", "HEAD") == head, "Research source changed during replay")
    if engine is not None:
        require(git(engine, "rev-parse", "HEAD") == expected_engine
                and not git(engine, "status", "--porcelain", "--untracked-files=all"),
                "Encabulator source changed during replay")
    receipt = {"schema": SCHEMA, "head": head, "tree": tree, "study": study,
               "research_head": RESEARCH, "engine_commit": expected_engine,
               "engine_tree": git(engine, "rev-parse", "HEAD^{tree}") if engine is not None else None,
               "payload_manifest_sha256": sha256((package / "SHA256SUMS").read_bytes()).hexdigest(),
               "commands_sha256": sha256((output / "commands.json").read_bytes()).hexdigest(),
               "execution": {"repository": str(repo), "output": str(output),
                             "engine": str(engine) if engine is not None else None,
                             "python": sys.executable},
               "finite_program_count": GROUPS[study.removeprefix("finite-")] if study.startswith("finite-") else None,
               "status": "PASS_FINITE_REPLAY_ONLY", "proof_acceptance": False,
               "canonical_admission": False, "independent_approval": False,
               "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
               "limitations": ["Finite certificate and numerical replay; infinite paper arguments remain separate.",
                              "Original dual/descent scripts remove their temporary proof directories; execution logs are retained."]}
    (output / "receipt.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True, indent=2))
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--study", choices=STUDIES, required=True)
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(args.repo, args.study, args.out, args.engine)


if __name__ == "__main__":
    main()
