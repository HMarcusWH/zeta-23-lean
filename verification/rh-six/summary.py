#!/usr/bin/env python3
"""Check the sealed results of the requested six or seven RH endpoints and write one index.

This reads evidence from finished jobs of the same workflow run. It compiles nothing and runs no
kernel. Any missing, failed, duplicated or inconsistent result is an error.
"""
import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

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


def latest(route, part, run, artifacts, scope="six"):
    """Select a job's newest artifact. A partial re-run keeps earlier successful ones."""
    pattern = re.compile(rf"rh-{scope}-{route}-{part}-{run['head_sha'][:8]}-{run['id']}-([1-9][0-9]*)")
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


def check_evidence(route, part, run, attempt, harness, files, source_sha256, *, source_commit, source_tree):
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
    same(summary, route=route, part=part, source_commit=source_commit, source_tree=source_tree, source=source_path(route),
         source_sha256=source_sha256, module=module, theorem=theorem, statement="RiemannHypothesis",
         axioms=AXIOMS, harness_sha=harness, run=run, attempt=attempt,
         evidence_sha256=digest(files["SHA256SUMS"]))
    require(re.fullmatch(r"[a-f0-9]{64}", summary.get("olean_sha256", "")),
            route + ": invalid compiled object digest")
    if part != "nanoda":
        same(summary, lean="PASS")
    if part != "lean":
        same(summary, nanoda="PASS")
    require(files.get("inputs.txt", b"").decode().splitlines() ==
            [source_commit, source_tree, harness, run, attempt, route, part, module, theorem], route + ": unexpected inputs")

    def commands_pass(commands, logs):
        require([c["log"] for c in commands] == logs and
                all(c["exit_code"] == 0 and c["sha256"] == sums.get(c["log"]) for c in commands),
                route + ": Lean build or fresh replay incomplete")

    if part == "lean":
        lean = read(route + "-lean.json")
        same(lean, head=source_commit, tree=source_tree, module=module, theorem=theorem, type="RiemannHypothesis",
             axioms=AXIOMS, source_sha256=source_sha256, olean_sha256=summary["olean_sha256"],
             lean=summary["compiler"])
        commands_pass(lean["commands"], ["build.log", route + "-axioms.log", route + "-fresh.log"])
        return summary
    if part == "both":
        record, log = read("tensor/receipt.json"), "tensor/tensor-comparator.log"
        kernels = ["Lean paranoid", "nanoda", "Lean default"]
        same(record, commit=source_commit, attempt=attempt, harness_sha=harness, verdict="PASS",
             statement="_root_.RiemannHypothesis", accepted_by=["Lean default", "Lean paranoid", "nanoda"])
        controls = read("tensor/controls.json")
        same(controls, accepted="clean", rejected=["wrong-statement", "extra-axiom", "tampered"])
        require(record["controls_sha256"] == sums["tensor/controls.json"], route + ": controls differ")
        require(record["root"]["axioms"][theorem] == AXIOMS, route + ": unexpected axioms")
        same(record["root"], module=module, source_sha256=source_sha256,
             olean_sha256=summary["olean_sha256"], exit=0)
        nanoda = record["tools"]["judge"]["sha256"]["nanoda_bin"]
    else:
        record, log = read("kernel/receipt.json"), "kernel/comparator.log"
        kernels = ["nanoda", "Lean default"]
        same(record, head=source_commit, run_attempt=attempt, statement="RiemannHypothesis",
             source_sha256=source_sha256, olean_sha256=summary["olean_sha256"], compiler=summary["compiler"],
             nanoda_accepted=True, lean_kernel_accepted=True)
        require(record["axioms"] == {theorem: AXIOMS, record["wrapper"]: AXIOMS}, route + ": unexpected axioms")
        commands_pass(read("lean-commands.json"), ["build.log"])
        nanoda = record["tools"]["nanoda_bin"]
    same(record, tree=source_tree, run_id=run, module=module, theorem=theorem, mathlib=summary["mathlib"],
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
    """A pair must independently produce the same compiled endpoint."""
    require([r["part"] for r in found] == parts(route) and all(r["route"] == route for r in found),
            route + ": missing or duplicated part")
    first = found[0]
    for other in found[1:]:
        for key in ("source_sha256", "module", "theorem", "compiler", "axioms", "olean_sha256"):
            require(first[key] == other[key], f"{route}: parts differ in {key}")
    require({k for r in found for k in ("lean", "nanoda") if r.get(k) == "PASS"} == {"lean", "nanoda"},
            route + ": both checks are required")
    return dict(route=route, module=first["module"], theorem=first["theorem"], lean="PASS", nanoda="PASS",
                same_olean=True, parts=found)


def listing(path, key):
    result, page = [], 1
    while True:
        rows = json.loads(api(f"{path}?per_page=100&page={page}"))[key]
        result += rows
        if len(rows) < 100:
            return result
        page += 1


def check_source(run, run_id, source_commit, source_tree, commit, scope="seven"):
    """Use the event SHA throughout, including reruns after main has advanced."""
    require(scope in ("six", "seven"), "invalid replay size")
    tagged = (run["event"] == "push" and scope == "seven" and
              "[verify-seven]" in commit.get("message", "").splitlines())
    require(run["id"] == run_id and run["path"] == WORKFLOW and (run["event"] == "workflow_dispatch" or tagged)
            and run["head_branch"] == "main" and run["head_sha"] == source_commit, "wrong workflow run")
    require(commit["sha"] == source_commit and commit["tree"]["sha"] == source_tree, "source tree differs")


NATIVE = "native_tensor"
NATIVE_TARGET = "Zeta23.NativeTensor.throughGeneratedPair"


def native_evidence(data, run, tree, attempt):
    """Reconstruct the clean S5, C1 and Finish receipt from the pinned checkout."""
    path = Path(__file__).resolve().parents[1] / "native-tensor-step4/verify_archive.py"
    spec = importlib.util.spec_from_file_location("native_receipts", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) and sum(f.file_size for f in z.infolist()) < 2**30,
                "invalid native artifact")
        receipt = reader.live(z, run["head_sha"], tree, run["id"], attempt)
        check_log(NATIVE, z.read("checks/native-comparator.log"), reader.KERNELS)
    require(receipt["theorem"] == NATIVE_TARGET and receipt["module"] == "NativeTensor.Finish" and
            receipt["axioms"] == AXIOMS and receipt["reused"] == 0, "native endpoint differs")
    return dict(receipt, route=NATIVE, part="both", lean="PASS", nanoda="PASS",
                source_commit=run["head_sha"], source_tree=tree, harness_sha=run["head_sha"],
                run=str(run["id"]), attempt=str(attempt))


def check_inventory(results, scope):
    names = {route: theorem for route, (_, theorem) in ROUTES.items()}
    if scope == "seven":
        names[NATIVE] = NATIVE_TARGET
    require(len(results) == len(names) and {r["route"]: r["theorem"] for r in results} == names,
            "wrong endpoint inventory")
    for r in results:
        expected = ["both"] if r["route"] == NATIVE else parts(r["route"])
        require([p["part"] for p in r["parts"]] == expected and r["lean"] == r["nanoda"] == "PASS",
                "incomplete route: " + r["route"])


def collect(repo, run_id, source_commit, source_tree, out, scope):
    root = "repos/" + repo
    prefix = f"{root}/actions/runs/{run_id}"
    run = json.loads(api(prefix))
    commit = json.loads(api(f"{root}/git/commits/{source_commit}"))
    check_source(run, run_id, source_commit, source_tree, commit, scope)
    jobs, artifacts = listing(prefix + "/jobs", "jobs"), listing(prefix + "/artifacts", "artifacts")

    def get_job(route, part):
        job = check_job(route, part, run, jobs)
        attempt, artifact = latest(route, part, run, artifacts, scope)
        require(attempt == job["run_attempt"], f"{route} {part}: stale job artifact")
        data = api(f"{root}/actions/artifacts/{artifact['id']}/zip")
        require(artifact["digest"] == "sha256:" + digest(data), f"{route} {part}: artifact digest differs")
        (out / (artifact["name"] + ".zip")).write_bytes(data)
        info = dict(job_url=job["html_url"], artifact=artifact["name"], artifact_digest=artifact["digest"])
        return data, attempt, info

    results = []
    for route in ROUTES:
        source = digest(api(f"{root}/contents/{source_path(route)}?ref={source_commit}",
                            "-H", "Accept: application/vnd.github.raw+json"))
        found = []
        for part in parts(route):
            data, attempt, info = get_job(route, part)
            summary = check_evidence(route, part, run_id, attempt, source_commit, unpack(data), source,
                                     source_commit=source_commit, source_tree=source_tree)
            found.append(dict(summary, **info))
            print("PASS", route, part, info["job_url"], flush=True)
        results.append(combine(route, found))
    if scope == "seven":
        data, attempt, info = get_job(NATIVE, "both")
        record = native_evidence(data, run, source_tree, attempt)
        source = digest(api(f"{root}/contents/{record['source']}?ref={source_commit}",
                            "-H", "Accept: application/vnd.github.raw+json"))
        require(source == record["source_sha256"], "Finish source differs")
        results.append(dict(route=NATIVE, module=record["module"], theorem=record["theorem"],
                            lean="PASS", nanoda="PASS", parts=[dict(record, **info)]))
        print("PASS", NATIVE, "both", info["job_url"], flush=True)
    check_inventory(results, scope)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--scope", required=True, choices=["six", "seven"])
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    source_commit = os.environ["GITHUB_SHA"]
    source_tree = os.environ["SOURCE_TREE"]
    results = collect(os.environ["GITHUB_REPOSITORY"], int(os.environ["GITHUB_RUN_ID"]),
                      source_commit, source_tree, args.out, args.scope)
    schema = "zeta23.rh-seven.summary.v1" if args.scope == "seven" else "zeta23.rh-six.summary.v2"
    index = dict(schema=schema, source_commit=source_commit, source_tree=source_tree,
                 formal_validation="PASS", project_admission="PENDING", routes=results)
    (args.out / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n")
    lines = [f"## {args.scope.title()} RH endpoints · Lean and Nanoda", "",
             f"Source `{source_commit}`. Formal validation **PASS**. Project admission **PENDING**.", "",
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
