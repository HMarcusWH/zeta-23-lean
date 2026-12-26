#!/usr/bin/env python3
"""Check the sealed results of this run's eleven RH endpoint jobs and write one index.

This reads evidence from finished jobs of the same workflow run. It compiles nothing and runs no
kernel. Any missing, failed, duplicated or inconsistent result is an error.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

SOURCE = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
TREE = "b85e60d623a9e3172e33091a1738de678e2677da"
WORKFLOW = ".github/workflows/rh-six-main.yml"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
REF = "Zeta23.RHReference."
ROUTES = {
    "strict": (REF + "CompactEnergyAdapter", REF + "riemannHypothesis_compact_literal_ramp_candidate"),
    "compact_windows": (REF + "CompactWindowAdapter", REF + "riemannHypothesis_compact_windows"),
    "compact_displacement": (REF + "CompactDisplacementAdapter", REF + "riemannHypothesis_compact_displacement"),
    "native_windows": (REF + "NativeDirectWindowAdapter", REF + "riemannHypothesis_native_direct_windows"),
    "native_displacement": (REF + "NativeDirectDisplacementAdapter",
                            REF + "riemannHypothesis_native_direct_displacement"),
    "tensor": ("S5Transfer.Tensor", "Zeta23.S5Transfer.tensor_rh"),
}
SEAL_STEP = "Bind results to the source, checker and invocation"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_path(route):
    path = ROUTES[route][0].replace(".", "/") + ".lean"
    return "research/S5Transfer/" + path if route == "tensor" else path


def parts(route):
    return ["both"] if route == "tensor" else ["lean", "nanoda"]


def latest(route, part, run, artifacts):
    """Select a job's newest artifact. A partial re-run keeps earlier successful ones."""
    pattern = re.compile(rf"rh-six-{route}-{part}-{SOURCE[:8]}-{run['id']}-([1-9][0-9]*)")
    found = {}
    for a in artifacts:
        match = pattern.fullmatch(a["name"])
        if match:
            attempt = int(match[1])
            require(attempt not in found, f"{route} {part}: repeated artifact")
            found[attempt] = a
    require(found, f"{route} {part}: no artifact")
    attempt = max(found)
    a = found[attempt]
    require(attempt <= run["run_attempt"] and not a["expired"] and a["workflow_run"]["id"] == run["id"] and
            a["workflow_run"]["head_sha"] == run["head_sha"], f"{route} {part}: artifact unavailable")
    return attempt, a


def check_job(route, part, run, jobs):
    """Check GitHub's own record of the job, not the artifact's claim."""
    found = [j for j in jobs if j["name"] == f"{route} · {part}"]
    require(len(found) == 1, f"{route} {part}: expected exactly one job")
    job = found[0]
    require(job["status"] == "completed" and job["conclusion"] == "success" and
            job["head_sha"] == run["head_sha"], f"{route} {part}: job did not succeed")
    require([s["conclusion"] for s in job["steps"] if s["name"] == SEAL_STEP] == ["success"],
            f"{route} {part}: results were not sealed")
    return job


def check_log(route, data, kernels):
    lines = data.decode("utf-8").splitlines()
    for kernel in kernels:
        start, accept = f"Running {kernel} kernel on solution", f"{kernel} kernel accepts the solution"
        require(lines.count(start) == lines.count(accept) == 1 and lines.index(start) < lines.index(accept),
                f"{route}: no acceptance by {kernel}")
    require(lines.count("Your solution is okay!") == 1 and "rejected the solution" not in "\n".join(lines),
            route + ": comparator did not accept")


def check_evidence(route, part, run, attempt, harness, files, source_sha256):
    """Recheck one evidence bundle, given as a mapping from path to bytes."""
    module, theorem = ROUTES[route]
    run, attempt = str(run), str(attempt)

    def read(name):
        require(name in files, f"{route}: missing {name}")
        return json.loads(files[name])

    def same(record, **expected):
        for key, value in expected.items():
            require(record.get(key) == value, f"{route}: unexpected {key}")

    summary = read("summary.json")
    require("SHA256SUMS" in files, route + ": missing SHA256SUMS")
    sums = {}
    for line in files["SHA256SUMS"].decode().splitlines():
        value, name = line.split("  ", 1)
        require(name not in sums, route + ": repeated checksum")
        sums[name] = value
    require(sums == {n: digest(d) for n, d in files.items() if n not in {"SHA256SUMS", "summary.json"}},
            route + ": files differ from SHA256SUMS")
    same(summary, route=route, part=part, source_commit=SOURCE, source_tree=TREE, source=source_path(route),
         source_sha256=source_sha256, module=module, theorem=theorem, statement="RiemannHypothesis",
         axioms=AXIOMS, harness_sha=harness, run=run, attempt=attempt,
         evidence_sha256=digest(files["SHA256SUMS"]))
    if part != "nanoda":
        same(summary, lean="PASS")
    if part != "lean":
        same(summary, nanoda="PASS")
    require(files.get("inputs.txt", b"").decode().splitlines() ==
            [SOURCE, TREE, harness, run, attempt, route, part, module, theorem], route + ": unexpected inputs")

    def commands_pass(commands, logs):
        require([c["log"] for c in commands] == logs and
                all(c["exit_code"] == 0 and c["sha256"] == sums.get(c["log"]) for c in commands),
                route + ": Lean build or fresh replay incomplete")

    if part == "lean":
        lean = read(route + "-lean.json")
        same(lean, head=SOURCE, tree=TREE, module=module, theorem=theorem, type="RiemannHypothesis",
             axioms=AXIOMS, source_sha256=source_sha256, olean_sha256=summary["olean_sha256"],
             lean=summary["compiler"])
        commands_pass(lean["commands"], ["build.log", route + "-axioms.log", route + "-fresh.log"])
        return summary
    if part == "both":
        record, log = read("tensor/receipt.json"), "tensor/tensor-comparator.log"
        kernels = ["Lean paranoid", "nanoda", "Lean default"]
        same(record, commit=SOURCE, attempt=attempt, harness_sha=harness, verdict="PASS",
             statement="_root_.RiemannHypothesis", accepted_by=["Lean default", "Lean paranoid", "nanoda"])
        controls = read("tensor/controls.json")
        same(controls, accepted="clean", rejected=["wrong-statement", "extra-axiom", "tampered"])
        require(record["controls_sha256"] == sums["tensor/controls.json"], route + ": controls differ")
        require(record["root"]["axioms"][theorem] == AXIOMS, route + ": unexpected axioms")
        nanoda = record["tools"]["judge"]["sha256"]["nanoda_bin"]
    else:
        record, log = read("kernel/receipt.json"), "kernel/comparator.log"
        kernels = ["nanoda", "Lean default"]
        same(record, head=SOURCE, run_attempt=attempt, statement="RiemannHypothesis",
             source_sha256=source_sha256, olean_sha256=summary["olean_sha256"], compiler=summary["compiler"],
             nanoda_accepted=True, lean_kernel_accepted=True)
        require(record["axioms"] == {theorem: AXIOMS, record["wrapper"]: AXIOMS}, route + ": unexpected axioms")
        commands_pass(read("lean-commands.json"), ["build.log"])
        nanoda = record["tools"]["nanoda_bin"]
    same(record, tree=TREE, run_id=run, module=module, theorem=theorem, mathlib=summary["mathlib"],
         exports=summary["exports"], comparator_log_sha256=sums.get(log))
    require(summary["nanoda_sha256"] == nanoda and summary["comparator_sha256"] == sums[log],
            route + ": checker identity differs")
    check_log(route, files[log], kernels)
    return summary


def unpack(data):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        members = [m for m in archive.infolist() if not m.is_dir()]
        require(len({m.filename for m in members}) == len(members), "duplicate file in artifact")
        require(sum(m.file_size for m in members) < 2 ** 30, "artifact is unexpectedly large")
        return {m.filename: archive.read(m) for m in members}


def api(path, *options):
    return subprocess.check_output(["gh", "api", *options, path])


def combine(route, found):
    """Join the parts of one route. Independent builds need the same source and compiler."""
    first = found[0]
    for other in found[1:]:
        for key in ("source_sha256", "module", "theorem", "compiler", "axioms"):
            require(first[key] == other[key], f"{route}: parts differ in {key}")
    require({k for r in found for k in ("lean", "nanoda") if r.get(k) == "PASS"} == {"lean", "nanoda"},
            route + ": both checks are required")
    # Recorded, not required: separate builds need not give identical object files.
    return dict(route=route, module=first["module"], theorem=first["theorem"], lean="PASS", nanoda="PASS",
                same_olean=len({r["olean_sha256"] for r in found}) == 1, parts=found)


def listing(path, key):
    result, page = [], 1
    while True:
        rows = json.loads(api(f"{path}?per_page=100&page={page}"))[key]
        result += rows
        if len(rows) < 100:
            return result
        page += 1


def collect(repo, run_id, harness, out):
    root = "repos/" + repo
    require(json.loads(api(f"{root}/git/commits/{SOURCE}"))["tree"]["sha"] == TREE, "source tree differs")
    prefix = f"{root}/actions/runs/{run_id}"
    run = json.loads(api(prefix))
    require(run["path"] == WORKFLOW and run["event"] == "push" and run["head_sha"] == harness, "wrong workflow run")
    jobs, artifacts = listing(prefix + "/jobs", "jobs"), listing(prefix + "/artifacts", "artifacts")
    results = []
    for route in ROUTES:
        source = digest(api(f"{root}/contents/{source_path(route)}?ref={SOURCE}",
                            "-H", "Accept: application/vnd.github.raw+json"))
        found = []
        for part in parts(route):
            job = check_job(route, part, run, jobs)
            attempt, artifact = latest(route, part, run, artifacts)
            data = api(f"{root}/actions/artifacts/{artifact['id']}/zip")
            require(artifact["digest"] == "sha256:" + digest(data), f"{route} {part}: artifact digest differs")
            summary = check_evidence(route, part, run_id, attempt, harness, unpack(data), source)
            (out / (artifact["name"] + ".zip")).write_bytes(data)
            found.append(dict(summary, job_url=job["html_url"], artifact=artifact["name"],
                              artifact_digest=artifact["digest"]))
            print("PASS", route, part, job["html_url"], flush=True)
        results.append(combine(route, found))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    results = collect(os.environ["GITHUB_REPOSITORY"], int(os.environ["GITHUB_RUN_ID"]),
                      os.environ["GITHUB_SHA"], args.out)
    index = dict(schema="zeta23.rh-six.summary.v2", source_commit=SOURCE, source_tree=TREE,
                 formal_validation="PASS", project_admission="PENDING", routes=results)
    (args.out / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n")
    lines = ["## Six RH endpoints · Lean and Nanoda", "",
             f"Source `{SOURCE}`. Formal validation **PASS**. Project admission **PENDING**.", "",
             "| Route | Theorem | Lean | Nanoda | Jobs |", "| --- | --- | --- | --- | --- |"]
    for r in results:
        links = " ".join(f"[{p['part']}]({p['job_url']})" for p in r["parts"])
        lines.append(f"| {r['route']} | `{r['theorem']}` | {r['lean']} | {r['nanoda']} | {links} |")
    text = "\n".join(lines) + "\n"
    print(text)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            stream.write(text)


if __name__ == "__main__":
    main()
