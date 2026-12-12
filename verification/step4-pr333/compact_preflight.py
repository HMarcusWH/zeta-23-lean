"""Probe the two repaired compact leaves in dependency order, without admission."""
import argparse
import json
from pathlib import Path
import subprocess
import time

from closure_successor import sha256
from m36_policy import require
from replay_successor import direct_elaboration_args, direct_elaboration_profile
from s3_direct import CONT, HERE, S3, build_module, diagnostic, git, run, save, timing

ROW = S3 + "ComparisonFormsOfRowPos"
SELECTOR = CONT + "FixedConductorQuadraticSelector"
ERRORS = {ROW: ":43:64: error: Application type mismatch", SELECTOR: ":67:62: error: unsolved goals"}
DECLS = {
    ROW: ["s3_exists_comparison_forms_of_row_pos"],
    SELECTOR: [CONT + "fixed_conductor_prime_count_of_ap",
               CONT + "quadratic_primeError_selector_of_fixed_conductor_counts",
               CONT + "quadratic_primeError_selector_of_ap_vk"],
}


def check_leaf(stage, out, module):
    """Use the exact original path under a separate root for the failing source."""
    label = module.split(".")[-1]
    path = module.replace(".", "/") + ".lean"
    ledger = json.loads((HERE / "r3-research-intake-20261212/CI_REPAIRS.json").read_bytes())
    row, = [r for r in ledger["sources"] if r["path"] == path]
    require(sha256(stage / path) == row["postimage_sha256"], "unexpected repaired leaf " + label)
    obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
    require(obj.is_file(), "missing freshly elaborated leaf " + label)
    probe = out / (label + "Consumer.lean")
    probe.write_text("import " + module + "\n" + "".join("#check @" + name + "\n" for name in DECLS[module]))
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    options = direct_elaboration_args(path, profile)
    run(stage, out, label + "-consumer", ["lake", "env", "lean", *options, str(probe)])
    control = out / "historical-control"
    previous = control / path
    previous.parent.mkdir(exist_ok=True, parents=True)
    previous.write_bytes(git("show", ledger["diagnostic_head"] + ":" + path))
    require(sha256(previous) == row["preimage_sha256"], "unexpected historical control " + label)
    log = out / (label + "-historical.log")
    start = time.monotonic()
    with log.open("xb") as stream:
        rc = subprocess.run(["lake", "env", "lean", *options, "--root=" + str(control), str(previous)],
                            cwd=stage, stdout=stream, stderr=subprocess.STDOUT).returncode
    timing(out, label + "-historical", start, rc, expected_exit=1)
    text = log.read_text(errors="replace")
    if rc != 1 or label + ".lean" + ERRORS[module] not in text:
        raise ValueError("wrong failure for " + label + "\n" + diagnostic(text))
    save(out / (label + "-preflight.json"), {
        "module": module, "profile": profile, "historical_exit": rc, "historical_log_sha256": sha256(log),
        "preimage_sha256": sha256(previous), "postimage_sha256": sha256(stage / path),
        "object_sha256": sha256(obj), "consumer_sha256": sha256(probe), "proof_acceptance": False})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    build_module(args.stage, args.out, ROW)
    check_leaf(args.stage, args.out, ROW)
