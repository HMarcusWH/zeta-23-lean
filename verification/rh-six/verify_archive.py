#!/usr/bin/env python3
"""Verify the archived GitHub receipts offline. This does not run either kernel."""
import json
from pathlib import Path

import summary
from summary import digest, require, unpack

RUN = 51996539046
ARCHIVE = Path(__file__).resolve().parent / "archive" / str(RUN)
# GitHub artifact 17944485908. These pins describe this historical run only.
ZIP_SHA256 = "93c9827d9a48d13a1f386b430279144b96ed80263093ad411b9033a3c1007cb0"
SOURCE = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
TREE = "b85e60d623a9e3172e33091a1738de678e2677da"
HARNESS = "c0ce5052ef5ebfc37addd8861baa345b8ad8d19a"
STAGE_SHA256 = "97e33382cfd58cdc7c5055bd5e40dcc6e500dfe42a9b9e072fcc8857a75a9553"
# Lean, Nanoda, or the single combined tensor job.
JOBS = {
    "strict": (160766673831, 160766673806),
    "compact_windows": (160766673901, 160766673885),
    "compact_displacement": (160766673839, 160766673800),
    "native_windows": (160766673880, 160766673803),
    "native_displacement": (160766673877, 160766673859),
    "tensor": (160766673854,),
}


def source_hash(route, part, files):
    """Use the original staging record, independent of the current checkout."""
    if route == "tensor":
        receipt = json.loads(files["tensor/receipt.json"])
        build = receipt["build"]
        require(build == json.loads(files["tensor/success.json"]) and
                build["modules_sha256"] == digest(files["tensor/modules.jsonl"]),
                "tensor: build record differs")
        rows = [json.loads(line) for line in files["tensor/modules.jsonl"].splitlines()]
        require(len(rows) == len({row["module"] for row in rows}) == build["count"] == 1016 and
                all(row["exit"] == 0 and row["log_sha256"] == digest(files[f"tensor/logs/{row['module']}.log"])
                    for row in rows), "tensor: incomplete module records")
        root = receipt["root"]
        require(root in rows and root["module"] == summary.ROUTES[route][0] and
                root["olean_sha256"] == json.loads(files["summary.json"])["olean_sha256"],
                "tensor: root differs")
        return root["source_sha256"]

    stage = json.loads(files["source.json"])
    require(digest(files["source.json"]) == STAGE_SHA256 and
            stage["head"] == SOURCE and stage["tree"] == TREE, f"{route}: staging record differs")
    if part == "lean":
        lean = json.loads(files[f"{route}-lean.json"])
        require(lean["stage_receipt_sha256"] == STAGE_SHA256 and
                lean["check_sha256"] == digest(files[f"{route}.lean"]), f"{route}: Lean receipt differs")
    else:
        kernel = json.loads(files["kernel/receipt.json"])
        require(kernel["mathlib"] == stage["packages"]["mathlib"] and
                all(kernel["exports"][name]["source_sha256"] == digest(files[f"kernel/{name}.lean"])
                    for name in ("SixChallenge", "SixSolution")), f"{route}: export inputs differ")
    return stage["files"][summary.source_path(route)]


def check_contents(contents):
    """Rebuild the historical index from the eleven sealed job archives."""
    expected = {"index.json"}
    routes = []
    for route, jobs in JOBS.items():
        found = []
        for part, job in zip(summary.parts(route), jobs, strict=True):
            name = f"rh-six-{route}-{part}-{SOURCE[:8]}-{RUN}-1"
            filename = name + ".zip"
            expected.add(filename)
            require(filename in contents, f"missing {filename}")
            data = contents[filename]
            files = unpack(data)
            result = summary.check_evidence(
                route, part, RUN, 1, HARNESS, files, source_hash(route, part, files),
                source_commit=SOURCE, source_tree=TREE)
            found.append(dict(result, artifact=name, artifact_digest="sha256:" + digest(data),
                              job_url=f"https://github.com/HMarcusWH/zeta-23-lean/actions/runs/{RUN}/job/{job}"))
        routes.append(summary.combine(route, found))
    require(set(contents) == expected, "unexpected archive contents")
    index = dict(schema="zeta23.rh-six.summary.v2", source_commit=SOURCE, source_tree=TREE,
                 formal_validation="PASS", project_admission="PENDING", routes=routes)
    require(index == json.loads(contents["index.json"]), "index differs from checked receipts")
    return routes


def verify(data, index):
    require(digest(data) == ZIP_SHA256, "summary.zip differs from GitHub artifact 17944485908")
    contents = unpack(data)
    require(index == contents["index.json"], "index.json differs from the original archive")
    return check_contents(contents)


if __name__ == "__main__":
    results = verify((ARCHIVE / "summary.zip").read_bytes(), (ARCHIVE / "index.json").read_bytes())
    for result in results:
        print("PASS", result["theorem"])
    print(f"Verified 11 archived job receipts from run {RUN} at {SOURCE}. Project admission remains pending.")
