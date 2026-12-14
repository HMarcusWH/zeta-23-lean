"""Probe the two repaired compact leaves in dependency order, without admission."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

from closure_successor import sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from replay_successor import direct_elaboration_args, direct_elaboration_profile
from s3_execution import CONT, HERE, S3, build_module, diagnostic, git, run, save, timing

ROW = S3 + "ComparisonFormsOfRowPos"
SELECTOR = CONT + "FixedConductorQuadraticSelector"
ERRORS = {ROW: ":40:32: error: Type mismatch", SELECTOR: ":67:62: error: unsolved goals"}
ROW_REPAIR = "ci/COMPARISON_FORMS_REPAIR_20261214.json"
ROW_REPAIR_SHA256 = "29ecfe1cf679d7bd49c0b8d4ab5a607dae39658630bbe263a567060edb5aa844"
ROW_SUCCESSOR = "ci/COMPARISON_FORMS_REPAIR_V2_20261214.json"
ROW_SUCCESSOR_SHA256 = "78932649b074cd91553b55e9baca320fbeb01363bfb9112e869028ef9709a4e6"
ROW_SUCCESSOR_ERROR = ":40:21: error: Application type mismatch"
DECLS = {
    ROW: ["s3_exists_comparison_forms_of_row_pos"],
    SELECTOR: [CONT + "fixed_conductor_prime_count_of_ap",
               CONT + "quadratic_primeError_selector_of_fixed_conductor_counts",
               CONT + "quadratic_primeError_selector_of_ap_vk"],
}


def repair_records(module):
    """Authenticate the entire repair chain, retaining both failed S3 sources."""
    require(module in DECLS, "unknown compact leaf")
    path = module.replace(".", "/") + ".lean"
    ledger_path = HERE / "r3-research-intake-20261212/CI_REPAIRS.json"
    successor_path = HERE / ROW_REPAIR
    require(sha256(successor_path) == ROW_REPAIR_SHA256, "comparison repair transition changed")
    successor = json.loads(successor_path.read_bytes())
    require(successor["schema"] == "STEP4_COMPARISON_FORMS_REPAIR_V1"
            and successor["path"] == ROW.replace(".", "/") + ".lean"
            and successor["proof_acceptance"] is False
            and sha256(ledger_path) == successor["historical_ledger_sha256"],
            "historical comparison repair ledger changed")
    ledger = json.loads(ledger_path.read_bytes())
    row, = [r for r in ledger["sources"] if r["path"] == path]
    if module == ROW:
        require(row["postimage_blob"] == successor["preimage_blob"]
                and row["postimage_sha256"] == successor["preimage_sha256"]
                and successor["diagnostic"] == ERRORS[ROW], "comparison repair predecessor differs")
        latest_path = HERE / ROW_SUCCESSOR
        require(sha256(latest_path) == ROW_SUCCESSOR_SHA256, "comparison successor transition changed")
        latest = json.loads(latest_path.read_bytes())
        require(latest["schema"] == "STEP4_COMPARISON_FORMS_REPAIR_V2"
                and latest["path"] == path and latest["proof_acceptance"] is False
                and latest["literal_headers_unchanged"] is True
                and latest["previous_repair"] == {"path": ROW_REPAIR, "sha256": ROW_REPAIR_SHA256}
                and latest["historical_ledger_sha256"] == successor["historical_ledger_sha256"]
                and latest["preimage_blob"] == successor["postimage_blob"]
                and latest["preimage_sha256"] == successor["postimage_sha256"]
                and latest["diagnostic"] == ROW_SUCCESSOR_ERROR,
                "comparison successor predecessor differs")
        records = [successor, latest]
    else:
        records = [{**row, "diagnostic_head": ledger["diagnostic_head"],
                    "diagnostic_tree": ledger["diagnostic_tree"], "diagnostic": ERRORS[module]}]
    for record in records:
        head = record["diagnostic_head"]
        git("merge-base", "--is-ancestor", head, "HEAD")
        require(git("rev-parse", head + "^{tree}").decode().strip() == record["diagnostic_tree"],
                "compact diagnostic tree differs")
        require(git("rev-parse", head + ":" + path).decode().strip() == record["preimage_blob"],
                "compact diagnostic blob differs")
    return records


def repair_record(module):
    """Return the latest transition for callers that inspect the current leaf."""
    row = repair_records(module)[-1]
    return row["diagnostic_head"], row


def row_consumer(row):
    """Use a separately retained literal fixture, never the candidate's inferred type."""
    fixture = row["expected_fixture"]
    require(fixture["path"] == "expected/ComparisonFormsOfRowPosExpected.lean"
            and fixture["declaration"] == "Step4PR333Expected.ComparisonFormsOfRowPos",
            "unexpected comparison fixture")
    expected = HERE / fixture["path"]
    require(sha256(expected) == fixture["sha256"], "comparison expected fixture changed")
    root, = DECLS[ROW]
    # The historical helper accepts dotted identifiers only. Adapt its two
    # literal constant references to this fixed global declaration; do not
    # introduce an alias whose annotated type could hide a changed candidate.
    qualified = "Step4PR333Preflight." + root
    rigid = challenge(qualified, fixture["declaration"])
    require(rigid.count("`" + qualified) == 2, "comparison rigid challenge template changed")
    rigid = rigid.replace("`" + qualified, "`" + root)
    return ("import Lean\nimport " + ROW + "\n" + expected.read_text() + "\n"
            + f"example : {fixture['declaration']} := @{root}\n"
            + rigid
            + f"\nset_option pp.universes false in\n#print axioms {root}\n")


def check_row_header(row, before, after):
    pattern = r"^theorem\s+.*?(?=\s*:=\s*by)"
    old = re.findall(pattern, before.decode(), re.M | re.S)
    new = re.findall(pattern, after.decode(), re.M | re.S)
    require(len(old) == 1 and old == new
            and hashlib.sha256(old[0].encode()).hexdigest() == row["literal_header_sha256"],
            "comparison public theorem header changed")


def check_leaf(stage, out, module):
    """Use the exact original path under a separate root for the failing source."""
    label = module.split(".")[-1]
    path = module.replace(".", "/") + ".lean"
    records = repair_records(module)
    row = records[-1]
    require(sha256(stage / path) == row["postimage_sha256"], "unexpected repaired leaf " + label)
    obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
    require(obj.is_file(), "missing freshly elaborated leaf " + label)
    probe = out / (label + "Consumer.lean")
    consumer = {"kind": "declaration-presence"}
    if module == ROW:
        check_row_header(row, git("show", row["diagnostic_head"] + ":" + path),
                         (stage / path).read_bytes())
        probe.write_text(row_consumer(row))
        consumer = {"kind": "literal-exact-type-and-axioms", "expected_fixture": row["expected_fixture"]}
    else:
        probe.write_text("import " + module + "\n" + "".join("#check @" + name + "\n" for name in DECLS[module]))
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    options = direct_elaboration_args(path, profile)
    consumer_log = run(stage, out, label + "-consumer", ["lake", "env", "lean", *options, str(probe)])
    if module == ROW:
        text = consumer_log.read_text()
        root, = DECLS[module]
        axioms = parse_axiom_report(root, text)
        require(text.count(MARKER) == 1 and axioms is not None, "comparison type or axiom check failed")
        consumer["axioms"] = {root: axioms}
    controls = []
    for record in records:
        head = record["diagnostic_head"]
        control = out / "historical-control" / head
        previous = control / path
        previous.parent.mkdir(exist_ok=True, parents=True)
        previous.write_bytes(git("show", head + ":" + path))
        require(sha256(previous) == record["preimage_sha256"], "unexpected historical control " + label)
        name = label + "-historical-" + head[:8]
        log = out / (name + ".log")
        start = time.monotonic()
        with log.open("xb") as stream:
            rc = subprocess.run(["lake", "env", "lean", *options, "--root=" + str(control), str(previous)],
                                cwd=stage, stdout=stream, stderr=subprocess.STDOUT).returncode
        timing(out, name, start, rc, expected_exit=1)
        text = log.read_text(errors="replace")
        if rc != 1 or label + ".lean" + record["diagnostic"] not in text:
            raise ValueError("wrong failure for " + label + " at " + head + "\n" + diagnostic(text))
        controls.append({"head": head, "tree": record["diagnostic_tree"], "exit": rc,
                         "expected_diagnostic": record["diagnostic"], "log_sha256": sha256(log),
                         "source_sha256": sha256(previous)})
    save(out / (label + "-preflight.json"), {
        "module": module, "profile": profile, "historical_controls": controls,
        "historical_exit": controls[-1]["exit"], "historical_log_sha256": controls[-1]["log_sha256"],
        "preimage_sha256": controls[-1]["source_sha256"], "postimage_sha256": sha256(stage / path),
        "object_sha256": sha256(obj), "consumer_sha256": sha256(probe), "consumer": consumer,
        "consumer_log_sha256": sha256(consumer_log), "proof_acceptance": False})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    build_module(args.stage, args.out, ROW)
    check_leaf(args.stage, args.out, ROW)
