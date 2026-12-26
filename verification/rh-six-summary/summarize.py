#!/usr/bin/env python3
"""Check the sealed results of all six RH endpoint jobs and write one index.

This reads evidence from finished workflow jobs. It compiles nothing and runs no
kernel. Any missing, failed, duplicated or inconsistent result is an error.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import zipfile

SOURCE = "c60de92bdcee566dcf9436fc26fecb2dc8ed09ad"
TREE = "b85e60d623a9e3172e33091a1738de678e2677da"
WORKFLOW = ".github/workflows/rh-six-main.yml"
# Only these reviewed harness commits may supply results.
HARNESSES = {
    "61a6c8322c2af1c0c74f03468ab021cdd24135f3",
    "f7d7305d6d6ac419030c975ff8c0f9ceb5dae2e6",
}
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


def check_selection(selection):
    require(isinstance(selection, dict) and set(selection) == set(ROUTES),
            "runs.json must name each of the six routes once")
    for route, entry in selection.items():
        require(isinstance(entry, dict) and set(entry) == {"run_id", "attempt"} and
                all(type(v) is int and v > 0 for v in entry.values()),
                route + ": need a positive integer run_id and attempt")


def unique_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def check_job(route, entry, run, jobs):
    """Check GitHub's own record of the run and the job, not the artifact's claim."""
    require(run["id"] == entry["run_id"] and run["path"] == WORKFLOW and run["event"] == "push",
            route + ": wrong workflow run")
    require(run["head_sha"] in HARNESSES, route + ": unreviewed harness commit")
    found = [j for j in jobs if j["name"] == route + " · Lean + Nanoda"]
    require(len(found) == 1, route + ": expected exactly one job")
    job = found[0]
    require(job["status"] == "completed" and job["conclusion"] == "success" and
            job["run_attempt"] == entry["attempt"] and job["head_sha"] == run["head_sha"],
            route + ": job did not succeed in this attempt")
    require([s["conclusion"] for s in job["steps"] if s["name"] == SEAL_STEP] == ["success"],
            route + ": results were not sealed")
    return job


def check_log(route, data, kernels):
    lines = data.decode("utf-8").splitlines()
    for kernel in kernels:
        start, accept = f"Running {kernel} kernel on solution", f"{kernel} kernel accepts the solution"
        require(lines.count(start) == lines.count(accept) == 1 and lines.index(start) < lines.index(accept),
                f"{route}: no acceptance by {kernel}")
    require(lines.count("Your solution is okay!") == 1 and "rejected the solution" not in "\n".join(lines),
            route + ": comparator did not accept")


def check_evidence(route, entry, harness, files, source_sha256):
    """Recheck one evidence bundle, given as a mapping from path to bytes."""
    module, theorem = ROUTES[route]
    run, attempt = str(entry["run_id"]), str(entry["attempt"])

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
    same(summary, route=route, source_commit=SOURCE, source_tree=TREE, source=source_path(route),
         source_sha256=source_sha256, module=module, theorem=theorem, statement="RiemannHypothesis",
         axioms=AXIOMS, harness_sha=harness, run=run, attempt=attempt, lean="PASS", nanoda="PASS",
         evidence_sha256=digest(files["SHA256SUMS"]))
    require(files.get("inputs.txt", b"").decode().splitlines() ==
            [SOURCE, TREE, harness, run, attempt, route, module, theorem], route + ": unexpected inputs")

    if route == "tensor":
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
             source_sha256=source_sha256, nanoda_accepted=True, lean_kernel_accepted=True)
        require(record["axioms"] == {theorem: AXIOMS, record["wrapper"]: AXIOMS}, route + ": unexpected axioms")
        lean = read(route + "-lean.json")
        same(lean, head=SOURCE, tree=TREE, module=module, theorem=theorem, type="RiemannHypothesis",
             axioms=AXIOMS, source_sha256=source_sha256, olean_sha256=record["olean_sha256"])
        commands = lean["commands"]
        require([c["log"] for c in commands] == ["build.log", route + "-axioms.log", route + "-fresh.log"] and
                all(c["exit_code"] == 0 and c["sha256"] == sums.get(c["log"]) for c in commands),
                route + ": Lean build or fresh replay incomplete")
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


def collect(repo, selection, out):
    root = "repos/" + repo
    commit = json.loads(api(f"{root}/git/commits/{SOURCE}"))
    require(commit["tree"]["sha"] == TREE, "source tree differs")
    results = []
    for route in ROUTES:
        entry = selection[route]
        prefix = f"{root}/actions/runs/{entry['run_id']}"
        run = json.loads(api(prefix))
        jobs = json.loads(api(f"{prefix}/attempts/{entry['attempt']}/jobs?per_page=100"))["jobs"]
        job = check_job(route, entry, run, jobs)
        name = f"rh-six-{route}-{SOURCE[:8]}-{entry['run_id']}-{entry['attempt']}"
        found = json.loads(api(f"{prefix}/artifacts?per_page=100&name={name}"))["artifacts"]
        require(len(found) == 1 and found[0]["name"] == name and not found[0]["expired"] and
                found[0]["workflow_run"]["id"] == run["id"] and
                found[0]["workflow_run"]["head_sha"] == run["head_sha"], route + ": artifact unavailable")
        data = api(f"{root}/actions/artifacts/{found[0]['id']}/zip")
        require(found[0]["digest"] == "sha256:" + digest(data), route + ": artifact digest differs")
        source = api(f"{root}/contents/{source_path(route)}?ref={SOURCE}",
                     "-H", "Accept: application/vnd.github.raw+json")
        summary = check_evidence(route, entry, run["head_sha"], unpack(data), digest(source))
        (out / (name + ".zip")).write_bytes(data)
        results.append(dict(summary, job_url=job["html_url"], artifact=name, artifact_digest=found[0]["digest"]))
        print("PASS", route, job["html_url"], flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runs", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    selection = json.loads(args.runs.read_text(), object_pairs_hook=unique_keys)
    check_selection(selection)
    args.out.mkdir(parents=True)
    results = collect(os.environ["GITHUB_REPOSITORY"], selection, args.out)
    index = dict(schema="zeta23.rh-six.summary.v1", source_commit=SOURCE, source_tree=TREE,
                 formal_validation="PASS", project_admission="PENDING", routes=results)
    (args.out / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n")
    lines = ["## Six RH endpoints · Lean and Nanoda", "",
             f"Source `{SOURCE}`. Formal validation **PASS**. Project admission **PENDING**.", "",
             "| Route | Theorem | Lean | Nanoda | Job |", "| --- | --- | --- | --- | --- |"]
    lines += [f"| {r['route']} | `{r['theorem']}` | {r['lean']} | {r['nanoda']} | [log]({r['job_url']}) |"
              for r in results]
    text = "\n".join(lines) + "\n"
    print(text)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            stream.write(text)


if __name__ == "__main__":
    main()
