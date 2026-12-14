"""Reconcile current-attempt Step 4 comparison artifacts. No proof promotion."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), f"duplicate field in {path}")
        return dict(pairs)
    require(path.is_file() and not path.is_symlink(), f"missing regular file {path}")
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def check_report(path, scope, head, tree, lane):
    report = read(path)
    require(report.get("head") == head and report.get("tree") == tree and
            report.get("proof_acceptance") is False, f"source or admission mismatch in {path}")
    if scope == "r3-s3-actual7":
        require(report.get("schema") == "PR333_R3_S3_SUCCESSOR_REPEAT_V1" and
                report.get("status") == "PASS_DELIVERED_S3_RAW_TWO_PASS_COMPARISON" and
                report.get("independent_supplier_admitted") is False, f"S3 comparison failed in {path}")
        return
    require(report.get("scope") == scope, f"scope mismatch in {path}")
    if lane == "compact":
        require(report.get("schema") == "PR333_COMPACT_PROJECT_REPEAT_V2" and
                report.get("fresh_project_repeat") == "PASS_ACTUAL_RETAINED_OBJECTS_AND_REPARSED_EVIDENCE",
                f"compact comparison failed in {path}")
    elif lane == "native":
        require(report.get("schema") == "PR333_NATIVE_FULL_SCOPE_V2_REPEAT" and
                report.get("qualification") == "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
                f"native comparison failed in {path}")
        if scope == "mandatory":
            parts = {f"mandatory-part-{index}" for index in range(8)}
            roots = report.get("roots", [])
            require(report.get("partition_schema") == "PR333_NATIVE_MANDATORY_PARTITION_JOIN_V1" and
                    report.get("partition_count") == 8 and
                    set(report.get("partition_receipt_sha256", {})) == parts and
                    report.get("root_denominator") == len(roots) == 48 and
                    len({row["root"] for row in roots}) == 48 and
                    report.get("unit_denominator") == len({row["unit_id"] for row in roots}) == 46,
                    f"incomplete mandatory partition union in {path}")
    elif path.name == "r3-dependency-repeat.json":
        require(report.get("schema") == "PR333_R3_COMPACT_CLEAN_DEPENDENCY_REPEAT_V1" and
                report.get("both_repeats_reuse_authenticated_clean_compact_preparation") is True and
                report.get("supplemental_repeat_sha256") ==
                hashlib.sha256(path.with_name("r3-repeat.json").read_bytes()).hexdigest(),
                f"dependency comparison failed in {path}")
    else:
        expected = "NOT_REQUIRED_BY_STOCK_REPEAT" if path.name == "r2-stock-repeat.json" else "PASS_BOTH_REPEATS"
        require(report.get("schema") == "PR333_R2_REPEAT_V1" and
                report.get("status") == "PASS_RETAINED_STOCK_CLOSURE_REPEAT" and
                report.get("alternate") == expected, f"supplemental comparison failed in {path}")


def reconcile(root, plans, head, tree, run, attempt):
    expected = {}
    for lane, scopes in plans.items():
        require(isinstance(scopes, list) and scopes and len(scopes) == len(set(scopes)),
                f"empty or duplicate scope in {lane}")
        prefix = {"compact": "integrated-compact-repeat", "native": "integrated-native-full"}.get(lane, lane + "-repeat")
        for scope in scopes:
            require(re.fullmatch(r"[a-z0-9-]+", scope), f"invalid scope {scope!r}")
            files = {"compact": ["compact-repeat.json"], "native": ["native-full-gate.json"],
                     "r2": ["r2-stock-repeat.json", "r2-alternate-repeat.json"]}.get(
                         lane, ["r3-repeat.json"] if scope == "r3-s3-actual7" else
                         ["r3-repeat.json", "r3-dependency-repeat.json"])
            expected[f"{prefix}-{scope}-{run}-{attempt}"] = (lane, scope, files)
    actual = {p.name for p in root.iterdir()}
    require(set(expected) == actual, f"missing {sorted(expected.keys() - actual)}, unexpected {sorted(actual - expected.keys())}")
    for name, (lane, scope, files) in expected.items():
        folder = root / name
        require(not folder.is_symlink() and {p.name for p in folder.iterdir()} == set(files),
                f"wrong comparison files in {name}")
        for filename in files:
            check_report(folder / filename, scope, head, tree, lane)
    return len(expected)


if __name__ == "__main__":
    env = os.environ
    head = env["SOURCE_SHA"]
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == head,
            "unexpected reducer checkout")
    tree = subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], text=True).strip()
    if "PAIR_CAMPAIGN" in env:
        plans = {env["PAIR_CAMPAIGN"]: json.loads(env["PAIR_SCOPES"])}
    else:
        plans = {"native": json.loads(env["NATIVE_SCOPES"]), "compact": json.loads(env["COMPACT_SCOPES"])}
        require((len(plans["native"]), len(plans["compact"])) == (6, 18), "integrated denominator differs")
    count = reconcile(Path(env["RUNNER_TEMP"]) / "pair-reports", plans, head, tree,
                      env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"])
    require(env["PAIR_JOBS"] == "success", "one or more producer or comparison jobs failed")
    print(json.dumps({"head": head, "tree": tree, "comparison_pairs": count, "proof_acceptance": False}))
