"""Read-only Actions measurement and replay ordering. No acceptance or cache decisions.

Collect every reported attempt, lane and step for a PR head using a read-only gh token.
  python3 .github/scripts/build_telemetry.py collect HMarcusWH/zeta-23-lean HEAD_SHA > jobs.json
Propose a longest-first replay order from measured, successful jobs for review.
  python3 .github/scripts/build_telemetry.py order jobs.json > /tmp/replay-candidate.yml
The candidate retains the original tuples, workflow text, flags and scheduling limit.
"""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import sys
import time


ERROR = re.compile(rb"\berror(?:\([^()\r\n]+\)|\[[^\]\r\n]+\])?:|::error|Traceback \(", re.I)


def measure(stage, cmd):
    """Stream phase output, preserve status and emit Linux process accounting to the job log."""
    start = datetime.now(timezone.utc)
    clock = time.monotonic()
    disk = shutil.disk_usage(".").free
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    first = None
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
            if first is None and ERROR.search(line):
                first = line[:500].decode(errors="replace").strip()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    env = os.environ
    info = {"stage": stage, "head": head, "runner": env.get("RUNNER_NAME"),
            "attempt": env.get("GITHUB_RUN_ATTEMPT"), "run": env.get("GITHUB_RUN_ID"),
            "job": env.get("GITHUB_JOB"), "scope": env.get("STEP4_REPLAY_SCOPE"),
            "epoch": env.get("STEP4_REPLAY_EPOCH"), "purpose": env.get("STEP4_REPLAY_PURPOSE"),
            "start": start.isoformat(), "end": datetime.now(timezone.utc).isoformat(),
            "wall_seconds": round(time.monotonic() - clock, 3),
            "cpu_seconds": round(usage.ru_utime + usage.ru_stime, 3),
            "max_child_rss_kib": usage.ru_maxrss,
            "free_bytes_before": disk, "free_bytes_after": shutil.disk_usage(".").free,
            "exit": proc.returncode, "first_error": first if proc.returncode else None}
    print("CI_PHASE " + json.dumps(info, sort_keys=True))
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode


def pages(path, key):
    # gh follows Link headers, including attempts with more than 100 jobs.
    result = subprocess.check_output(["gh", "api", "--paginate", "--slurp", path], text=True)
    data = json.loads(result)
    rows = [item for page in data for item in page[key]]
    if not data or len({item["id"] for item in rows}) != len(rows) or len(rows) != data[0]["total_count"]:
        raise ValueError(f"incomplete or changing {key} inventory, recollect after completion")
    return rows


def delta(start, end):
    if start and end:
        return (datetime.fromisoformat(end.replace("Z", "+00:00")) -
                datetime.fromisoformat(start.replace("Z", "+00:00"))).total_seconds()
    return None


def collect(repo, head):
    if not re.fullmatch(r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+", repo) or not re.fullmatch("[0-9a-f]{40}", head):
        raise ValueError("expect owner/repository and exact head SHA")
    base = f"repos/{repo}/actions/runs"
    runs = pages(f"{base}?event=pull_request&head_sha={head}&per_page=100", "workflow_runs")
    if not runs:
        raise ValueError("no PR runs for this head")
    for run in runs:
        if run["head_sha"] != head:
            raise ValueError("unexpected run head")
        for attempt in range(1, run["run_attempt"] + 1):
            path = f"{base}/{run['id']}/attempts/{attempt}/jobs?per_page=100"
            jobs = pages(path, "jobs")
            ends = {j["name"]: j["completed_at"] for j in jobs if j["conclusion"] == "success"}
            for j in jobs:
                if j["run_id"] != run["id"] or j.get("run_attempt", attempt) != attempt:
                    raise ValueError("attempt identity mismatch")
                row = {k: j.get(k) for k in ("name", "id", "status", "conclusion", "html_url",
                                              "created_at", "started_at", "completed_at", "runner_name", "steps")}
                row.update(head=head, run=run["id"], attempt=attempt, workflow=run["path"])
                row["elapsed_seconds"] = delta(j["started_at"], j["completed_at"])
                # Created-to-start may include dependencies, never label it queue time.
                row["created_to_start_seconds"] = delta(j.get("created_at"), j["started_at"])
                if run["path"].endswith("step4-pr333-canonical.yml") and j["name"] == "independent":
                    row["producer_to_start_seconds"] = delta(ends.get("producer"), j["started_at"])
                for step in row["steps"] or []:
                    step["elapsed_seconds"] = delta(step.get("started_at"), step.get("completed_at"))
                yield row


def order(workflow, rows):
    samples = defaultdict(list)
    for row in rows:
        if (row["workflow"].endswith("/step4-pr333-orchestrate.yml") and row["conclusion"] == "success"
                and row["elapsed_seconds"] is not None and row["elapsed_seconds"] > 0):
            samples[row["name"]].append(row["elapsed_seconds"])
    start = workflow.index("          - epoch:")
    end = workflow.index("    name: Replay ", start)
    groups = re.findall(r"          - epoch: (\S+)\n            scope: (\S+)\n            purpose: (\S+)\n",
                        workflow[start:end])
    def render(group):
        return "          - epoch: %s\n            scope: %s\n            purpose: %s\n" % group
    if (len(set(groups)) != 99 or Counter(x[2] for x in groups) != {"stock": 85, "independent-repeat": 14}
            or "".join(map(render, groups)) != workflow[start:end]):
        raise ValueError("unrecognized replay inventory, review it first")
    def score(entry):
        matches = samples.get("Replay " + " / ".join(entry))
        if not matches:
            raise ValueError(f"no successful timing for {entry}, retain the reviewed order")
        return statistics.median(matches)
    ordered = sorted(groups, key=score, reverse=True)
    return workflow[:start] + "".join(map(render, ordered)) + workflow[end:]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    phase = commands.add_parser("phase")
    phase.add_argument("stage")
    phase.add_argument("cmd", nargs="+")
    collect_cli = commands.add_parser("collect")
    collect_cli.add_argument("repo")
    collect_cli.add_argument("head")
    order_cli = commands.add_parser("order")
    order_cli.add_argument("results", type=Path, nargs="+")
    args = cli.parse_args()
    if args.action == "phase":
        sys.exit(measure(args.stage, args.cmd))
    if args.action == "collect":
        print(json.dumps(list(collect(args.repo, args.head)), indent=2))
    else:
        source = Path(__file__).resolve().parents[1] / "workflows/step4-pr333-orchestrate.yml"
        jobs = [job for path in args.results for job in json.loads(path.read_bytes())]
        print(order(source.read_text(), jobs), end="")
