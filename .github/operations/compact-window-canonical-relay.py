"""Stage the exact generated patch on the isolated compact result branch."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

REPO = "HMarcusWH/zeta-23-lean"
HEAD = "944b8d2e5e4e22fadae74f5798e7313ea5352e2e"
TREE = "9ad839570a188708e7079a56dc230cc9a7116ede"
STRICT_BASE = "3aefdaa46a4a16c5fd9978b9cf65b251c38ca2c1"
STRICT_HEAD = "6c4e2eb4807b525ed943c143cdef4ced4df81911"
STRICT_TREE = "64c1c061bfb80a4f9e59a654eaaf5dab3f7e6980"
RUN, ATTEMPT, JOB, ARTIFACT = 46197040296, 1, 141154231980, 15291705580
ARCHIVE_BYTES = 13_702_962
MAX_PATCH_BYTES = 100 * 1024 * 1024
ARCHIVE_SHA = "63a3eb53172c65f2daea714d33cd20b4095b93382ab2e8d2023e4c4072f91f22"
POLICY_SHA = "8d9f4a6364719d207ce63f828fcb290d740e44ec00bc952625b3ede2171410f3"
RESULT_REF = "refs/heads/ops/compact-window-canonical-result-944b8d2e"
MODULE = "research.RHRC.integration.documentation_combined.compact_window_scope"
CHANGED = [
    "research/RHRC/ffbbp/generated/RHKG_CANDIDATE_REDUCTION_ASSURANCE.json",
    "research/RHRC/graph/generated/DOCUMENT_SEMANTIC_CLOSURE.json",
    "research/RHRC/graph/generated/ENTRYPOINT_REACHABILITY.json",
    "research/RHRC/graph/generated/MODULE_SEMANTIC_CLOSURE.json",
    "research/RHRC/graph/generated/REPOSITORY_COVERAGE.json",
    "research/RHRC/graph/generated/UNRESOLVED_GRAPH_ITEMS.json",
    "research/RHRC/graph/generated/lean_modules.jsonl",
    "research/RHRC/graph/generated/lean_source_declarations.jsonl",
    "research/RHRC/graph/generated/registry_nodes.jsonl",
    "research/RHRC/graph/generated/relations/relations-0.jsonl",
    "research/RHRC/graph/generated/relations/relations-1.jsonl",
    "research/RHRC/graph/generated/relations/relations-2.jsonl",
    "research/RHRC/graph/generated/relations/relations-3.jsonl",
    "research/RHRC/graph/generated/relations/relations-4.jsonl",
    "research/RHRC/graph/generated/relations/relations-5.jsonl",
    "research/RHRC/graph/generated/relations/relations-6.jsonl",
    "research/RHRC/graph/generated/relations/relations-7.jsonl",
    "research/RHRC/graph/generated/relations/relations-8.jsonl",
    "research/RHRC/graph/generated/relations/relations-9.jsonl",
    "research/RHRC/graph/generated/relations/relations-a.jsonl",
    "research/RHRC/graph/generated/relations/relations-b.jsonl",
    "research/RHRC/graph/generated/relations/relations-c.jsonl",
    "research/RHRC/graph/generated/relations/relations-d.jsonl",
    "research/RHRC/graph/generated/relations/relations-e.jsonl",
    "research/RHRC/graph/generated/relations/relations-f.jsonl",
    "research/RHRC/graph/generated/repository_files.jsonl",
    "research/RHRC/integration/generated/RH_CORE_SOURCE_ONLY_THEOREMS.jsonl",
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_RESOLUTION.jsonl",
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_SUMMARY.json",
    "research/RHRC/ool/generated/RHKG_OOL_PHASE_ATLAS.json",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])


def value(*args):
    return git(*args).decode().strip()


def digest(payload):
    return sha256(payload).hexdigest()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "--method", "GET", path]))


def artifact_path():
    run_path = f"repos/{REPO}/actions/runs/{RUN}/attempts/{ATTEMPT}"
    run = api(run_path)
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["head_sha"] == HEAD and run["repository"]["full_name"] == REPO
            and run["event"] == "pull_request"
            and run["path"].split("@", 1)[0] == ".github/workflows/documentation.yml",
            "Exact documentation workflow attempt differs")
    listing = api(run_path + "/jobs?per_page=100")
    require(listing["total_count"] == len(listing["jobs"]), "Incomplete job listing")
    jobs = [job for job in listing["jobs"] if job["id"] == JOB]
    require(len(jobs) == 1 and jobs[0]["name"] ==
            "Compact repair canonical products and current-head freshness"
            and jobs[0]["conclusion"] == "failure", "Invalid canonical job identity")
    steps = {step["name"]: step["conclusion"] for step in jobs[0]["steps"]}
    require(steps["Regenerate and check all canonical products"] == "success"
            and steps["Require current committed products to match the canonical producer"] == "failure",
            "Producer steps differ from the expected stale-only outcome")
    path = f"repos/{REPO}/actions/artifacts/{ARTIFACT}"
    record = api(path)
    require(record["id"] == ARTIFACT and record["expired"] is False
            and record["workflow_run"]["id"] == RUN
            and record["name"] == f"compact-canonical-{RUN}-{ATTEMPT}"
            and record["digest"] == "sha256:" + ARCHIVE_SHA
            and record["size_in_bytes"] == ARCHIVE_BYTES, "Artifact identity differs")
    return path


def member(bundle, name, limit):
    require(bundle.getinfo(name).file_size <= limit, f"Excessive member size: {name}")
    return bundle.read(name)


def read_review(folder):
    archive = folder / "canonical.zip"
    with archive.open("xb") as output:
        subprocess.run(["gh", "api", "--method", "GET", artifact_path() + "/zip"],
                       stdout=output, check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and digest(archive.read_bytes()) == ARCHIVE_SHA,
            "Downloaded archive differs")
    with ZipFile(archive) as bundle:
        require(len(bundle.namelist()) == len(set(bundle.namelist())), "Ambiguous ZIP names")
        report = json.loads(member(bundle, "canonical-freshness.json", 128_000))
        require(member(bundle, "input-head-tree.txt", 1_000).decode().split() == [HEAD, TREE],
                "Archive source identity differs")
        patch = member(bundle, "generated-state.patch", MAX_PATCH_BYTES)
        patch_ref = member(bundle, "generated-state.patch.sha256", 1_000).decode().split()
        patch_sha = digest(patch)
        require(patch and patch_ref == [patch_sha, "generated-state.patch"], "Patch identity differs")
    require(report["schema"] == "COMPACT_WINDOW_CANONICAL_FRESHNESS_V1"
            and report["checked_commit"] == HEAD and report["checked_tree"] == TREE
            and report["path_policy"] == POLICY_SHA and report["candidate_regeneration"] == "PASS"
            and report["candidate_check"] == "PASS" and report["proof_acceptance"] is False
            and report["current_head_freshness"] == "STALE_REVIEWED_PATCH_REQUIRED"
            and report["changed_generated_paths"] == CHANGED
            and report["active_product_count"] == 77 and report["frozen_product_count"] == 4,
            "Canonical freshness receipt differs")
    patch_file = folder / "generated-state.patch"
    patch_file.write_bytes(patch)
    return patch_file, report, patch_sha


def check_source(flag):
    return json.loads(subprocess.check_output([sys.executable, "-B", "-m", MODULE, flag]))


def stage(patch, report):
    require(value("rev-parse", "HEAD") == HEAD and value("rev-parse", "HEAD^{tree}") == TREE
            and not git("status", "--porcelain", "--untracked-files=all"),
            "The exact source worktree is unavailable")
    before = check_source("--check")
    require(before["status"] == "PASS_SOURCE_SCOPE_ONLY" and before["checked_commit"] == HEAD
            and before["checked_tree"] == TREE and before["path_policy"] == POLICY_SHA,
            "Source scope does not match the reviewed receipt")
    from research.RHRC.integration.documentation_combined import compact_window_scope as scope

    _base, active, _archive = scope.baseline(Path.cwd())
    frozen = set(scope.combined.historical.round6.FROZEN_PRODUCTS)
    require(len(active) == 77 and len(frozen) == 4
            and set(report["generated_sha256"]) == set(active) and set(CHANGED) <= set(active)
            and not set(CHANGED) & set(frozen), "Generated product inventory differs")
    require(value("rev-parse", f"{STRICT_HEAD}^{{tree}}") == STRICT_TREE
            and value("merge-base", HEAD, STRICT_HEAD) == STRICT_BASE,
            "The strict CI predecessor identity differs")
    require(scope.generated_delta(scope.tree(Path.cwd(), STRICT_BASE),
                                  scope.tree(Path.cwd(), STRICT_HEAD), active) == CHANGED,
            "Strict parent has a different authored or generated-path scope")
    git("apply", "--check", "--index", "--whitespace=error-all", "--", str(patch))
    git("apply", "--index", "--whitespace=error-all", "--", str(patch))
    changed = git("diff", "--cached", "--name-status", "--no-renames", "-z", "HEAD").decode().split("\x00")
    expected = [item for name in CHANGED for item in ("M", name)] + [""]
    require(changed == expected, "Staged delta is outside the exact 30-file scope")
    git("diff", "--cached", "--check")
    require(not git("diff", "--name-only", "-z")
            and not git("ls-files", "--others", "--exclude-standard", "-z"),
            "Patch left unstaged or undeclared files")
    for name, expected_sha in report["generated_sha256"].items():
        require(digest(git("show", ":" + name)) == expected_sha, f"Generated bytes differ: {name}")
    result_tree = value("write-tree")
    result = value("-c", "user.name=github-actions[bot]",
                   "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                   "commit-tree", result_tree, "-p", HEAD, "-p", STRICT_HEAD,
                   "-m", "Publish compact-window generated products and preserve strict CI ancestry")
    git("checkout", "--detach", result)
    require(value("show", "-s", "--format=%P", result) == f"{HEAD} {STRICT_HEAD}"
            and value("rev-parse", "HEAD") == result
            and value("rev-parse", "HEAD^{tree}") == result_tree, "Result commit differs")
    require(scope.generated_delta(scope.tree(Path.cwd(), HEAD), scope.tree(Path.cwd(), result), active)
            == CHANGED, "Only the exact reviewed regular generated blobs may change")
    source = check_source("--check")
    classification = check_source("--check-classification")
    require(source["status"] == "PASS_SOURCE_SCOPE_ONLY" and source["checked_commit"] == result
            and source["checked_tree"] == result_tree and classification["classification"] == "PASS"
            and not git("status", "--porcelain", "--untracked-files=all"),
            "Result did not pass exact source scope and classification")
    return result, result_tree


def main():
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "Unexpected repository")
    sys.path.insert(0, str(Path.cwd()))
    with tempfile.TemporaryDirectory(prefix="compact-canonical-") as directory:
        patch, report, patch_sha = read_review(Path(directory))
        result, result_tree = stage(patch, report)
    subprocess.run(["gh", "auth", "setup-git"], check=True)
    require(not git("ls-remote", "origin", RESULT_REF), "Result ref already exists")
    git("push", "--force-with-lease=" + RESULT_REF + ":", "origin", f"{result}:{RESULT_REF}")
    require(value("ls-remote", "origin", RESULT_REF) == f"{result}\t{RESULT_REF}", "Result ref differs")
    print(json.dumps({"schema": "COMPACT_CANONICAL_RELAY_V1", "commit": result,
                      "tree": result_tree, "parents": [HEAD, STRICT_HEAD], "ref": RESULT_REF,
                      "patch_sha256": patch_sha, "changed_paths": CHANGED,
                      "source_scope": "PASS", "classification": "PASS"}))


if __name__ == "__main__":
    main()
