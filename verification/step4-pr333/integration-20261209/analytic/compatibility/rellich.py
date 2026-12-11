"""Authenticated Lean-4.35 transport for the external Rellich restriction API.

Retain the upstream checkout, its original patch/index tree, configuration and
receipt. Compile a separate, fully enumerated tree with two changed sources.
No dependency pin or theorem statement is changed.
"""
import copy
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
MODULE = "RellichKondrachov.MeasureTheory.Function.LpSpace.Restrict"
SOURCE = "RellichKondrachov/MeasureTheory/Function/LpSpace/Restrict.lean"
REVISION = "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23"
BEFORE_TREE = "bfcc493ea4ec5071682badfba06ea30c0f40c2eb"
RESTRICT_TREE = "a780227cda98b7cd9fd3cde2ae50677014700aab"
AFTER_TREE = "95addedbe836dd5acd91e12237a295417a72db78"
SMOOTHING = "RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Smoothing"
MANIFEST_SHA256 = "1d183b2cda533d312da16a64a9816ce0c59e6c5bb841a13fbc9ec50c9dc723b3"
BEFORE_BLOB = "5d1561eda43a34a2e94485162972c0ad6a92a0c1"
AFTER_BLOB = "e52ca377ed6b7e5eee69f597e13e8bf3956573ac"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args])


def manifest():
    data = (HERE / "rellich-manifest.json").read_bytes()
    value = json.loads(data)
    require(digest(data) == MANIFEST_SHA256 and value["schema"] == "STEP4_RELLICH_COMPACT_COMPATIBILITY_V2"
            and value["restrict_only_tree"] == RESTRICT_TREE
            and value["original_revision"] == REVISION
            and value["original_patched_tree"] == BEFORE_TREE and value["effective_tree"] == AFTER_TREE
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["original_sources_changed"] is False
            and value["original_upstream_manifest_changed"] is False
            and value["proof_acceptance"] is False, "Rellich compatibility scope/epoch changed")
    require(digest((HERE / "RellichRestrict.patch").read_bytes()) == value["patch_sha256"], "Rellich patch changed")
    require([(r["module"], r["path"], r["replacement"]["count"]) for r in value["rows"]] ==
            [(MODULE, SOURCE, 3), (SMOOTHING, SMOOTHING.replace(".", "/") + ".lean", 2)],
            "Rellich compatibility population changed")
    row = value["rows"][0]
    require(row["path"] == SOURCE and row["module"] == MODULE
            and row["before_git_blob"] == BEFORE_BLOB and row["after_git_blob"] == AFTER_BLOB,
            "unreviewed Rellich compatibility source")
    return data, value


def transform(data, value, index=0):
    row = value["rows"][index]
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"], "wrong Rellich source preimage")
    replacement = row["replacement"]
    require(data.decode().count(replacement["before"]) == replacement["count"],
            "Rellich API application count differs")
    after = data.decode().replace(replacement["before"], replacement["after"]).encode()
    require(blob(after) == row["after_git_blob"] and digest(after) == row["after_sha256"], "wrong Rellich source postimage")
    return after


def effective_inventory(record, value):
    dependency = record["dependencies"]["rellich-kondrachov"]
    require(dependency["revision"] == REVISION and dependency["patched_tree"] == BEFORE_TREE
            and dependency["patch_sha256"] == value["original_patch_sha256"], "wrong original upstream receipt")
    sources = copy.deepcopy(record["source_sha256"])
    for row in value["rows"]:
        require(sources.get(row["module"]) == row["before_sha256"], "Rellich preimage missing from inventory")
        sources[row["module"]] = row["after_sha256"]
    return sources


def original(root, value):
    require(git(root, "rev-parse", "HEAD").decode().strip() == REVISION
            and git(root, "write-tree").decode().strip() == BEFORE_TREE, "original upstream identity changed")
    # Check every tracked file, including those outside the imported 15-module cone.
    subprocess.run(["git", "-C", str(root), "diff-files", "--quiet"], check=True)
    for row in value["rows"]:
        require(digest((root / row["path"]).read_bytes()) == row["before_sha256"], "original upstream source changed")


def effective_configuration(config, stage, effective):
    old = 'srcDir = ".family003/rellich-kondrachov"'
    new = 'srcDir = "' + effective.relative_to(stage).as_posix() + '"'
    text = config.read_text()
    require(text.count(old) == 1, "original Rellich Lake mapping missing or repeated")
    return text.replace(old, new).encode()


def prepare(stage, out, config, libraries, record, source_identity):
    data, value = manifest()
    relative = (HERE / "rellich-manifest.json").relative_to(REPO).as_posix()
    require(git(REPO, "show", "HEAD:" + relative) == data, "Rellich manifest not sealed")
    root = libraries["RellichKondrachov"]
    original(root, value)
    effective_sources = effective_inventory(record, value)
    effective = stage / ".family003/rellich-lean435"
    new_config = stage / "family003-integration.toml"
    receipt = out / "external-compatibility.json"
    require(not effective.exists() and not new_config.exists() and not receipt.exists(), "external overlay already exists")
    effective.mkdir()
    # Archive the exact authenticated index tree, excluding all untracked files,
    # cached objects and the original .git directory.
    archive = git(root, "archive", BEFORE_TREE)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for member in tar:
            path = PurePosixPath(member.name)
            require(not path.is_absolute() and ".." not in path.parts, "invalid upstream archive path")
            if member.isdir():
                continue
            require(member.isfile(), "non-regular upstream archive entry")
            destination = effective / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(tar.extractfile(member).read())
            destination.chmod(member.mode)
    subprocess.run(["git", "init", "-q", str(effective)], check=True)
    subprocess.run(["git", "-C", str(effective), "add", "."], check=True)
    require(git(effective, "write-tree").decode().strip() == BEFORE_TREE, "external preimage tree mismatch")
    for index, (row, tree) in enumerate(zip(value["rows"], (RESTRICT_TREE, AFTER_TREE), strict=True)):
        source = effective / row["path"]
        source.write_bytes(transform(source.read_bytes(), value, index))
        subprocess.run(["git", "-C", str(effective), "add", "--", row["path"]], check=True)
        require(git(effective, "write-tree").decode().strip() == tree, "external postimage tree mismatch")
    new_config.write_bytes(effective_configuration(config, stage, effective))
    result = {**source_identity, "schema": "STEP4_RELLICH_EFFECTIVE_SOURCE_V2",
        "status": "APPLIED_SOURCE_ONLY", "manifest_sha256": digest(data),
        "original_upstream_receipt_sha256": digest((out / "upstream.json").read_bytes()),
        "original_config_sha256": digest(config.read_bytes()), "effective_config_sha256": digest(new_config.read_bytes()),
        "original_revision": REVISION, "original_patched_tree": BEFORE_TREE, "effective_tree": AFTER_TREE,
        "effective_source_sha256": effective_sources, "source_change_count": 2,
        "restrict_only_tree": RESTRICT_TREE,
        "proof_acceptance": False, "canonical_admission": False}
    receipt.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    verify(stage, out, config, libraries, record, source_identity)
    return new_config


def verify(stage, out, config, libraries, record, source_identity):
    data, value = manifest()
    original(libraries["RellichKondrachov"], value)
    effective = stage / ".family003/rellich-lean435"
    new_config = stage / "family003-integration.toml"
    receipt = json.loads((out / "external-compatibility.json").read_text())
    expected_sources = effective_inventory(record, value)
    expected = {**source_identity, "schema": "STEP4_RELLICH_EFFECTIVE_SOURCE_V2",
        "status": "APPLIED_SOURCE_ONLY", "manifest_sha256": digest(data),
        "original_upstream_receipt_sha256": digest((out / "upstream.json").read_bytes()),
        "original_config_sha256": digest(config.read_bytes()), "effective_config_sha256": digest(new_config.read_bytes()),
        "original_revision": REVISION, "original_patched_tree": BEFORE_TREE, "effective_tree": AFTER_TREE,
        "effective_source_sha256": expected_sources, "source_change_count": 2,
        "restrict_only_tree": RESTRICT_TREE,
        "proof_acceptance": False, "canonical_admission": False}
    require(receipt == expected, "external effective-source receipt mismatch")
    require(new_config.read_bytes() == effective_configuration(config, stage, effective), "unreviewed external Lake changes")
    require(git(effective, "write-tree").decode().strip() == AFTER_TREE, "external effective tree changed")
    subprocess.run(["git", "-C", str(effective), "diff-files", "--quiet"], check=True)
    require(not git(effective, "ls-files", "--others", "--exclude-standard"), "untracked external source appeared")
    # Check all imported Rellich files against the effective source inventory.
    for module, expected_hash in expected_sources.items():
        if module.startswith("RellichKondrachov."):
            path = effective / Path(*module.split(".")).with_suffix(".lean")
            require(digest(path.read_bytes()) == expected_hash, "effective Rellich source changed")
    return receipt
