"""Profile a prepared, isolated Lake stage without writing project objects.

Run after building the dependencies in the stage, for example
  python3 -B research/RHRC/tools/profile_lean_modules.py --stage /tmp/compact \
      --group chain --out /tmp/chain-profile

The optional profiles are diagnostics. They do not replace a clean build,
the independent source and pin checks, type fixtures or kernel replay.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time
import tomllib


ROOT = Path(__file__).resolve().parents[3]
GROUPS = {
    "chain": (
        "Zeta23Arithmetic.New.Rows.HeckeValueHeight",
        "Zeta23Arithmetic.New.Seesaw.NamesAtSplitLevel",
        "Zeta23Arithmetic.New.Filling.FillingData",
        "Zeta23Arithmetic.New.Rows.Separation",
    ),
    "arithmetic": (
        "Zeta23Arithmetic.Lib.Shimura.Eigenspace.EigenQuotient",
        "Zeta23Arithmetic.New.Exchange.CrudeRows",
        "Zeta23Arithmetic.Lib.PadicComparison.Crystalline.CrystallineClasses",
        "Zeta23Arithmetic.New.Selmer.TwistTheorem",
        "Zeta23Arithmetic.New.Exchange.GridFirstColumns",
    ),
    "imports": (
        "Zeta23.OPICATerminal.Analytic.CharFamily",
        "Zeta23.Step4Compression.Common.Definitions",
        "Zeta23Arithmetic.Lib.General.LinearAlgebra.Base",
    ),
    "proofs": (
        "Zeta23.GammaFacts.IntMu",
        "Zeta23.ThmE.IntMuChi",
        "Zeta23.CCM.NativePositiveCompletionCertificate",
        "Zeta23.CCM.CanonicalPoleNeutralNormals",
    ),
}


def flatten(options, prefix=""):
    for key, value in options.items():
        if isinstance(value, dict):
            yield from flatten(value, prefix + key + ".")
        else:
            yield prefix + key, str(value).lower() if isinstance(value, bool) else str(value)


def lean_options(config, module):
    """Direct lean invocations do not inherit Lake's library options."""
    libraries = {lib["name"]: lib for lib in config["lean_lib"]}
    library = libraries[module.split(".")[0]]
    options = dict(flatten(config.get("leanOptions", {})))
    options.update(flatten(library.get("leanOptions", {})))
    return [*config.get("moreLeanArgs", []), *library.get("moreLeanArgs", []),
            *(f"-D{k}={v}" for k, v in sorted(options.items()))]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def profile(stage, out, modules, threshold):
    if stage.is_relative_to(ROOT) or out.is_relative_to(ROOT) or out.is_relative_to(stage):
        raise ValueError("Choose an isolated stage and a separate output outside the checkout")
    config = tomllib.loads((stage / "lakefile.toml").read_text())
    paths = {m: Path(*m.split(".")).with_suffix(".lean") for m in modules}
    inputs = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", *map(str, paths.values())]
    original = {p: digest(stage / p) for p in inputs}
    toolchain = (stage / "lean-toolchain").read_text().strip()
    compiler = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=stage, text=True).strip()
    if not compiler.startswith(f"Lean (version {toolchain.removeprefix('leanprover/lean4:v')},"):
        raise ValueError(f"Staged compiler differs from {toolchain}: {compiler}")
    out.mkdir(parents=True, exist_ok=False)
    results = {}
    summary = {"compiler": compiler, "source_sha256": original, "modules": results,
               "proof_acceptance": False}
    for module, source in paths.items():
        trace = out / (module + ".json")
        log = out / (module + ".log")
        command = ["lake", "env", "lean", *lean_options(config, module),
                   "--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.output.pp=true",
                   f"-Dtrace.profiler.threshold={threshold}", f"-Dtrace.profiler.output={trace}",
                   str(source)]
        start = time.perf_counter()
        with log.open("xb") as stream:
            status = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        produced = trace.is_file() and trace.stat().st_size > 0
        results[module] = {"command": command, "seconds": time.perf_counter() - start,
                           "exit": status.returncode, "log_sha256": digest(log),
                           "trace_sha256": digest(trace) if produced else None}
        summary["inputs_unchanged"] = all(digest(stage / p) == original[p] for p in inputs)
        (out / "profiles.json").write_text(json.dumps(summary, indent=2) + "\n")
        if not summary["inputs_unchanged"] or status.returncode or not produced:
            raise RuntimeError(f"Missing trace, failed elaboration or changed stage, see {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--group", choices=GROUPS)
    selection.add_argument("--module", choices=sorted(m for group in GROUPS.values() for m in group))
    parser.add_argument("--threshold-ms", type=int, default=10)
    args = parser.parse_args()
    if args.threshold_ms < 0:
        parser.error("threshold must be nonnegative")
    profile(args.stage.resolve(), args.out.resolve(),
            GROUPS[args.group] if args.group else [args.module], args.threshold_ms)


if __name__ == "__main__":
    main()
