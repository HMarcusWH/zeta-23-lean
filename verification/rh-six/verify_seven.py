"""Reconstruct the archived seven-route index and check each job's saved evidence."""
import json
from pathlib import Path

import summary
from summary import digest, require, unpack
from verify_archive import source_hash as historical_source_hash

RUN = 52383057227
SOURCE = "f2df1d937f1da73bd216174cf21344da90aeea81"
TREE = "33f809ec9710cf8abd71d836617972ecba022759"
ARCHIVE = Path(__file__).resolve().parent / "archive" / str(RUN)
# Original GitHub summary artifact 18103569622, attempt 1.
ZIP_SHA256 = "5c149f5a562bac85a655135340b7d84c92c000dd15fa2ebb2d1f3951c0dad598"
STAGE_SHA256 = "2aa23c3c43bb28cc491e19cfe79ee92eddba1364adbf9d0a2eb846d7f318dd16"
JOBS = {
    "strict": (162028973306, 162028973453),
    "compact_windows": (162028973354, 162028973281),
    "compact_displacement": (162028973347, 162028973348),
    "native_windows": (162028973278, 162028973492),
    "native_displacement": (162028973345, 162028973402),
    "tensor": (162028973374,),
    "native_tensor": (162028973050,),
}


def read_job(route, part, data):
    if route == summary.NATIVE:
        return summary.native_evidence(data, {"head_sha": SOURCE, "id": RUN}, TREE, 1)
    files = unpack(data)
    if route == "tensor":
        # The tensor reader uses the archived module records, independent of the five-route stage.
        source = historical_source_hash(route, part, files)
    else:
        stage = json.loads(files["source.json"])
        require(digest(files["source.json"]) == STAGE_SHA256 and stage["head"] == SOURCE
                and stage["tree"] == TREE, f"{route}: staging record differs")
        source = stage["files"][summary.source_path(route)]
    return summary.check_evidence(route, part, RUN, 1, SOURCE, files, source,
                                  source_commit=SOURCE, source_tree=TREE)


def reconstruct(contents):
    expected = {"index.json"}
    routes = []
    for route, jobs in JOBS.items():
        parts = ["both"] if route == summary.NATIVE else summary.parts(route)
        found = []
        for part, job in zip(parts, jobs, strict=True):
            name = f"rh-seven-{route}-{part}-{SOURCE[:8]}-{RUN}-1"
            filename = name + ".zip"
            expected.add(filename)
            require(filename in contents, "missing " + filename)
            data = contents[filename]
            result = read_job(route, part, data)
            found.append(dict(result, artifact=name, artifact_digest="sha256:" + digest(data),
                              job_url=f"https://github.com/HMarcusWH/zeta-23-lean/actions/runs/{RUN}/job/{job}"))
        if route == summary.NATIVE:
            routes.append(dict(route=route, module=result["module"], theorem=result["theorem"],
                               lean="PASS", nanoda="PASS", parts=found))
        else:
            routes.append(summary.combine(route, found))
    require(set(contents) == expected, "unexpected archive contents")
    summary.check_inventory(routes, "seven")
    return dict(schema="zeta23.rh-seven.summary.v1", source_commit=SOURCE, source_tree=TREE,
                formal_validation="PASS", project_admission="PENDING", routes=routes)


def verify(data, index):
    require(digest(data) == ZIP_SHA256, "summary.zip differs from GitHub artifact 18103569622")
    files = unpack(data)
    require(index == files["index.json"], "index.json differs from the original archive")
    rebuilt = reconstruct(files)
    require(rebuilt == json.loads(index), "index differs from checked receipts")
    return rebuilt


if __name__ == "__main__":
    result = verify((ARCHIVE / "summary.zip").read_bytes(), (ARCHIVE / "index.json").read_bytes())
    for row in result["routes"]:
        print("PASS", row["theorem"])
    print(f"Verified 12 archived job receipts at {SOURCE}. Manual admission remains pending.")
