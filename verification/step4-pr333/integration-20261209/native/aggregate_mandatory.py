"""Join every fixed mandatory partition after both complete native repeats.

Each partition runs the unchanged stock/type/binder/axiom/closure/runtime and
independent-kernel gates, with two independently rebuilt dependencies. This
join accounts for all 48 original roots and 46 units; partial jobs never create
the outward mandatory-scope receipt.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import qualify


def read(path):
    def unique(pairs):
        qualify.require(len(dict(pairs)) == len(pairs), "duplicate field in partition receipt")
        return dict(pairs)
    qualify.require(path.is_file() and not path.is_symlink(), "missing regular partition receipt")
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def combine(binding, reports):
    qualify.require(binding["scope"] == "mandatory" and binding["root_denominator"] == 48 and
                    binding["unit_denominator"] == 46 and binding["proof_acceptance"] is False,
                    "mandatory original scope binding differs")
    qualify.require(set(reports) == set(qualify.MANDATORY_PARTITIONS), "missing or unexpected mandatory partition")
    population = []
    for name in qualify.MANDATORY_PARTITIONS:
        report = reports[name]
        expected = qualify.mandatory_partition(binding["rows"], name)
        qualify.require(report.get("schema") == qualify.SCHEMA + "_REPEAT" and
                        report.get("scope") == name and report.get("head") == binding["head"] and
                        report.get("tree") == binding["tree"], "partition schema/source/scope differs")
        qualify.require(report.get("roots") == expected and report.get("root_denominator") == len(expected) and
                        report.get("unit_denominator") == len({row["unit_id"] for row in expected}),
                        "partition root or unit census differs")
        qualify.require(report.get("repeat") == "PASS_INDEPENDENT_DEPENDENCY_REBUILD" and
                        report.get("alternate") == "PASS_BOTH" and
                        report.get("runtime_authentication") == "PASS_BOTH" and
                        report.get("qualification") == "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
                        "partition lacks complete native qualification")
        qualify.require(report.get("proof_acceptance") is False and report.get("supplier_promotions") == 0,
                        "partition attempted project admission")
        receipts = report.get("input_receipts")
        qualify.require(isinstance(receipts, list) and len(receipts) == len(set(receipts)) == 2 and
                        all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) for value in receipts),
                        "partition needs two distinct retained input receipts")
        population.extend(row["root"] for row in expected)
    qualify.require(Counter(population) == Counter(row["root"] for row in binding["rows"]),
                    "mandatory partition union lost or duplicated a root")
    return {"schema": qualify.SCHEMA + "_REPEAT", "head": binding["head"], "tree": binding["tree"],
            "scope": "mandatory", "root_denominator": 48, "unit_denominator": 46, "roots": binding["rows"],
            "repeat": "PASS_INDEPENDENT_DEPENDENCY_REBUILD", "alternate": "PASS_BOTH",
            "runtime_authentication": "PASS_BOTH", "qualification": "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
            "partition_schema": "PR333_NATIVE_MANDATORY_PARTITION_JOIN_V1",
            "partition_count": len(qualify.MANDATORY_PARTITIONS),
            "input_receipts": {name: reports[name]["input_receipts"] for name in qualify.MANDATORY_PARTITIONS},
            "proof_acceptance": False, "supplier_promotions": 0}


def aggregate(repo, root, output, run, attempt):
    qualify.require(run.isdecimal() and attempt.isdecimal() and int(run) > 0 and int(attempt) > 0,
                    "invalid workflow run or attempt")
    expected = {f"integrated-native-partition-{name}-{run}-{attempt}": name
                for name in qualify.MANDATORY_PARTITIONS}
    qualify.require(root.is_dir() and not root.is_symlink() and
                    {path.name for path in root.iterdir()} == set(expected),
                    "current-attempt mandatory partition artifact inventory differs")
    reports, hashes = {}, {}
    for folder, name in expected.items():
        directory = root / folder
        qualify.require(directory.is_dir() and not directory.is_symlink() and
                        {path.name for path in directory.iterdir()} == {"native-full-gate.json"},
                        "mandatory partition artifact contents differ")
        path = directory / "native-full-gate.json"
        reports[name] = read(path)
        hashes[name] = qualify.digest(path)
    binding = qualify.bind_repo(repo.resolve(), "mandatory")
    result = combine(binding, reports)
    result.update(run_id=run, run_attempt=attempt, partition_receipt_sha256=hashes)
    qualify.require(not output.exists(), "mandatory aggregate output must be new")
    qualify.write(output, result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=qualify.REPO)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--attempt", required=True)
    args = parser.parse_args()
    result = aggregate(args.repo, args.root, args.out, args.run_id, args.attempt)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
