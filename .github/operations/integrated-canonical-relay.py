"""Reproduce the reviewed canonical patch on the exact integrated source."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


REPO = "HMarcusWH/zeta-23-lean"
HEAD = "84a4d27722bc29e10a6da689d4c3ca73cca9700c"
TREE = "9f27ca0c91c67e058966131a5e9620693e357d9e"
BASE = "b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2"
BASE_TREE = "75991d9af7dbf45da720825237cb7e6aec1bc9ac"
RUN, ATTEMPT = 46269477311, 1
PRODUCER_BRANCH = "integration/proof-stacks-20261129"
PRODUCER_WORKFLOW = ".github/workflows/documentation.yml"
PRODUCER_JOB = "Window proof canonical products and current-head freshness"
ARTIFACT_NAME = f"integrated-canonical-{RUN}-{ATTEMPT}"
RESULT_REF = "refs/heads/ops/integrated-canonical-result-84a4d277"
MODULE = "research.RHRC.integration.documentation_combined.merge_all_scope"
CANONICAL_SCHEMA = "INTEGRATED_PROOF_STACK_CANONICAL_FRESHNESS_V1"
SOURCE_SCHEMA = "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1"
POLICY_SHA = "3def01cff8dff1ce12bcb7c8545de5d7990fe37704880233e2121a2a569b7800"


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def hex_sha256(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def digest(data):
    return sha256(data).hexdigest()


def git(*args):
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1"}
    return subprocess.check_output(["git", *args], env=env)


def value(*args):
    return git(*args).decode("utf-8").strip()


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", "--method", "GET", endpoint]))


def read_pins(path):
    pins = json.loads(path.read_bytes())
    need(set(pins) == {"job_id", "artifact_id", "archive_size", "archive_sha256", "changed_paths"},
         "Review pin fields differ")
    for name in ("job_id", "artifact_id", "archive_size"):
        need(type(pins[name]) is int and pins[name] > 0, f"Fill the reviewed {name}")
    need(hex_sha256(pins["archive_sha256"]), "Fill the exact producer ZIP SHA256")
    paths = pins["changed_paths"]
    need(isinstance(paths, list) and paths and
         all(isinstance(name, str) and name for name in paths) and
         paths == sorted(set(paths)), "Fill the exact sorted reviewed changed-path list")
    return pins


def authenticate_artifact(pins):
    prefix = f"repos/{REPO}/actions"
    attempt = f"{prefix}/runs/{RUN}/attempts/{ATTEMPT}"
    run = api(attempt)
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD
         and run["head_branch"] == PRODUCER_BRANCH and run["repository"]["full_name"] == REPO
         and run["head_repository"]["full_name"] == REPO and run["event"] == "push"
         and run["path"].split("@", 1)[0] == PRODUCER_WORKFLOW and run["status"] == "completed"
         and run["conclusion"] == "failure", "Wrong exact producer run or outcome")
    listing = api(attempt + "/jobs?per_page=100")
    need(listing["total_count"] == len(listing["jobs"]), "Incomplete exact-attempt job listing")
    selected = [job for job in listing["jobs"] if job["id"] == pins["job_id"]]
    need(len(selected) == 1, "Expected exactly one selected producer job")
    job = selected[0]
    need(job["name"] == PRODUCER_JOB and job["head_sha"] == HEAD and job["run_attempt"] == ATTEMPT
         and job["status"] == "completed" and job["conclusion"] == "failure",
         "Wrong exact producer job")
    steps = {step["name"]: step["conclusion"] for step in job["steps"]}
    need(steps.get("Bind the exact window proof source and build unchanged canonical exporters") == "success"
         and steps.get("Regenerate and check all canonical products") == "success"
         and steps.get("Require current committed products to match the canonical producer") == "failure"
         and [name for name, result in steps.items()
              if name.startswith("Run actions/upload-artifact@") and result == "success"],
         "Producer did not pass generation and upload with only stale-current output")
    need([name for name, result in steps.items() if result == "failure"] ==
         ["Require current committed products to match the canonical producer"],
         "Producer failed another step")
    artifact_path = f"{prefix}/artifacts/{pins['artifact_id']}"
    record = api(artifact_path)
    need(record["id"] == pins["artifact_id"] and record["expired"] is False
         and record["workflow_run"]["id"] == RUN and record["name"] == ARTIFACT_NAME
         and record["digest"] == "sha256:" + pins["archive_sha256"]
         and record["size_in_bytes"] == pins["archive_size"], "Wrong producer artifact descriptor")
    return artifact_path


def member(archive, name, maximum):
    need(archive.getinfo(name).file_size <= maximum, f"Excessive ZIP member size: {name}")
    return archive.read(name)


def verify_scope(scope, head, tree):
    need(scope["schema"] == SOURCE_SCHEMA and scope["status"] == "PASS_SOURCE_SCOPE_ONLY"
         and scope["checked_commit"] == head and scope["checked_tree"] == tree
         and scope["base"] == BASE and scope["base_tree"] == BASE_TREE
         and scope["path_policy"] == POLICY_SHA and scope["canonical_product_count"] == 77
         and scope["unchanged_historical_product_count"] == 4
         and scope["preserved_matching_registered_shards"] == 16
         and scope["proof_acceptance"] is False and scope["canonical_admission"] is False,
         "Exact integrated source scope receipt differs")


def read_archive(path, folder, pins):
    need(path.stat().st_size == pins["archive_size"] and digest(path.read_bytes()) == pins["archive_sha256"],
         "Downloaded producer ZIP does not match the reviewed bytes")
    with ZipFile(path) as archive:
        names = archive.namelist()
        need(len(names) == len(set(names)), "Duplicate ZIP members")
        need(member(archive, "input-head-tree.txt", 1_000).decode().split() == [HEAD, TREE],
             "Wrong source commit or tree in the ZIP")
        verify_scope(json.loads(member(archive, "source-scope.json", 2_000_000)), HEAD, TREE)
        report = json.loads(member(archive, "canonical-freshness.json", 128_000))
        patch = member(archive, "generated-state.patch", 512 * 1024 * 1024)
        patch_sha = digest(patch)
        need(patch and member(archive, "generated-state.patch.sha256", 1_000).decode().split()
             == [patch_sha, "generated-state.patch"], "Patch digest differs")
        check_log = member(archive, "canonical-check.log", 64 * 1024 * 1024)
        need(b"RHRC DERIVED STATE: PASS" in check_log.splitlines(), "Canonical check log has no pass")
    need(report["schema"] == CANONICAL_SCHEMA and report["checked_commit"] == HEAD
         and report["checked_tree"] == TREE and report["path_policy"] == POLICY_SHA
         and report["candidate_regeneration"] == "PASS" and report["candidate_check"] == "PASS"
         and report["current_head_freshness"] == "STALE_REVIEWED_PATCH_REQUIRED"
         and report["changed_generated_paths"] == pins["changed_paths"]
         and report["active_product_count"] == 77 and report["frozen_product_count"] == 4
         and report["proof_acceptance"] is False, "Exact integrated canonical report differs")
    need(isinstance(report["generated_sha256"], dict) and len(report["generated_sha256"]) == 77
         and all(hex_sha256(sha) for sha in report["generated_sha256"].values()),
         "All 77 active output hashes are required")
    patch_path = folder / "generated-state.patch"
    patch_path.write_bytes(patch)
    return patch_path, patch_sha, report


def scope_command(flag):
    return json.loads(subprocess.check_output([sys.executable, "-B", "-m", MODULE, flag]))


def verify_inventory(active, frozen, shards, report, changed):
    need(len(active) == 77 and len(frozen) == 4 and len(shards) == 16
         and not active & frozen and shards <= active,
         "Exact active, frozen and registered shard sets differ")
    need(set(report["generated_sha256"]) == active and set(changed) <= active - shards,
         "Reviewed writes are outside the active mutable generated set")


def stage(patch, report, changed):
    need(value("rev-parse", "HEAD") == HEAD and value("rev-parse", "HEAD^{tree}") == TREE
         and not git("status", "--porcelain", "--untracked-files=all"),
         "Starting source checkout differs or is dirty")
    verify_scope(scope_command("--check"), HEAD, TREE)
    from research.RHRC.integration.documentation_combined import merge_all_scope as scope

    need(scope.POLICY_SHA256 == POLICY_SHA, "Integrated source policy differs")
    repo = Path.cwd()
    _base, active, _archive = scope.baseline(repo)
    frozen = set(scope.combined.historical.round6.FROZEN_PRODUCTS)
    shards = set(scope.REGISTERED_SHARDS)
    verify_inventory(active, frozen, shards, report, changed)
    git("apply", "--check", "--index", "--whitespace=error-all", "--", str(patch))
    git("apply", "--index", "--whitespace=error-all", "--", str(patch))
    expected = [item for path in changed for item in ("M", path)] + [""]
    staged = git("diff", "--cached", "--name-status", "--no-renames", "-z", "HEAD").decode().split("\0")
    need(staged == expected, "Staged changes differ from the reviewed exact path and mode census")
    git("diff", "--cached", "--check")
    need(not git("diff", "--name-only", "-z")
         and not git("ls-files", "--others", "--exclude-standard", "-z"),
         "Unexpected unstaged or undeclared files")
    for path, expected_sha in report["generated_sha256"].items():
        need(digest(git("show", ":" + path)) == expected_sha, "Generated digest differs: " + path)
    result_tree = value("write-tree")
    result = value("-c", "user.name=github-actions[bot]",
                   "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                   "commit-tree", result_tree, "-p", HEAD, "-m", "Publish integrated canonical products")
    git("checkout", "--detach", result)
    need(value("show", "-s", "--format=%P", result) == HEAD and value("rev-parse", "HEAD") == result
         and value("rev-parse", "HEAD^{tree}") == result_tree, "Wrong result tree or parent")
    need(scope.generated_delta(scope.tree(repo, HEAD), scope.tree(repo, result), active) == changed,
         "Commit has an authored, protected or mode/type change")
    verify_scope(scope_command("--check"), result, result_tree)
    classification = scope_command("--check-classification")
    need(classification["schema"] == SOURCE_SCHEMA and classification["classification"] == "PASS"
         and classification["terminal_claim"] == "RH_OPEN"
         and not git("status", "--porcelain", "--untracked-files=all"),
         "Committed source or classification check differs")
    return result, result_tree


def main(pin_path):
    need(os.environ["GITHUB_REPOSITORY"] == REPO, "Unexpected repository")
    pins = read_pins(Path(pin_path))
    sys.path.insert(0, str(Path.cwd()))
    with TemporaryDirectory(prefix="integrated-canonical-") as directory:
        folder = Path(directory)
        archive = folder / "canonical.zip"
        with archive.open("xb") as output:
            subprocess.run(["gh", "api", "--method", "GET", authenticate_artifact(pins) + "/zip"],
                           stdout=output, check=True)
        patch, patch_sha, report = read_archive(archive, folder, pins)
        result, tree = stage(patch, report, pins["changed_paths"])
    subprocess.run(["gh", "auth", "setup-git"], check=True)
    need(not value("ls-remote", "origin", RESULT_REF), "Isolated result ref already exists")
    git("push", "--force-with-lease=" + RESULT_REF + ":", "origin", f"{result}:{RESULT_REF}")
    need(value("ls-remote", "origin", RESULT_REF) == f"{result}\t{RESULT_REF}",
         "Result ref readback differs")
    print(json.dumps({"schema": "INTEGRATED_CANONICAL_RELAY_V1", "commit": result, "tree": tree,
                      "parent": HEAD, "ref": RESULT_REF, "run": RUN, "attempt": ATTEMPT,
                      "producer_job": pins["job_id"], "artifact": pins["artifact_id"],
                      "archive_sha256": pins["archive_sha256"], "patch_sha256": patch_sha,
                      "policy_sha256": POLICY_SHA, "changed_paths": pins["changed_paths"],
                      "source_scope": "PASS", "classification": "PASS", "proof_acceptance": False}))


if __name__ == "__main__":
    main(sys.argv[1])
