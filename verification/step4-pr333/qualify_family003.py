"""Replay OpenAI's Dirichlet 7/8 proof with the arithmetic selectors and closed endpoint."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from closure_successor import sha256
from m36_policy import parse_axiom_report, require
from qualify_shared import MATHLIB, toolchain
from s3_direct import CONT, build_module, identity, run, save


OPENAI = "231fff3d84657fd4e36282e32c099d048bbe6b68"
ORIGINAL_MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
PROOF_MODULE = "OAI.NumberTheory.DirichletL.Nonvanishing"
PROOF = "OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re"
RECEIVER = CONT + "PrimeErrorContourShift"
CLOSED_RECEIVER = CONT + "PrimeErrorClosedEndpoint"
TARGET = "Step4Family003.linear_selector"
QUADRATIC = "Step4Family003.quadratic_selector"
CLOSED = "Step4Family003.closed_populations"
POPULATION = "Step4Family003.restricted_populations"
# These are the third-party source libraries imported by this endpoint. Their
# revisions are read from the authenticated upstream manifest below.
PACKAGES = {"PrimeNumberTheoremAnd": "PrimeNumberTheoremAnd", "rellich-kondrachov": "RellichKondrachov"}
PROBE = f"""import {PROOF_MODULE}
import {RECEIVER}
import {CLOSED_RECEIVER}

open Filter
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common Zeta23.Step4Compression.Weighted.S1
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4Family003

private theorem nonvanishing : SevenEighthsNonvanishing := @{PROOF}

theorem linear_selector (P : Parameters) :
    ∀ᶠ T : ℝ in atTop, 24*T ∈ Set.Icc T (T^2) ∧ ∀ A ∈ Set.Icc 0 (Real.exp T),
      |primeError P.d P.N₀ (Real.exp (24*T)) - A*primeError P.d 1 (Real.exp (24*T))| ≤ Real.exp (-T) :=
  linear_primeError_selector_of_seven_eighths nonvanishing P

theorem quadratic_selector (P : Parameters) :
    ∀ᶠ T : ℝ in atTop, ∀ A ∈ Set.Icc 0 (Real.exp T),
      |primeError P.d P.N₀ (Real.exp (T^2)) - A*primeError P.d 1 (Real.exp (T^2))| ≤ Real.exp (-T) :=
  quadratic_primeError_selector_of_seven_eighths nonvanishing P

theorem closed_populations :
    (∀ κ : ℝ, 9/8 ≤ κ → CountRich {{d | Good κ d}}) ∧
    (∀ β T : ℝ, 7/8 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β-1)) :=
  populations_at_closed_eighth nonvanishing

theorem restricted_populations :
    (∀ κ : ℝ, 19/16 ≤ κ → CountRich {{d | Good κ d}}) ∧
    (∀ β T : ℝ, 43/48 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β-1)) :=
  populations_of_seven_eighths nonvanishing

end Step4Family003

set_option pp.universes false
#print axioms {PROOF}
#print axioms {TARGET}
#print axioms {POPULATION}
#print axioms {QUADRATIC}
#print axioms {CLOSED}
"""


def git_at(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])


def checkout(directory, url, revision, patterns=()):
    require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, "expected an immutable Git revision")
    directory.mkdir()
    git_at(directory, "init", "-q")
    git_at(directory, "remote", "add", "origin", url)
    git_at(directory, "fetch", "--quiet", "--depth=1", "--filter=blob:none", "--no-tags", "origin", revision)
    if patterns:
        git_at(directory, "sparse-checkout", "set", "--no-cone", *patterns)
    git_at(directory, "checkout", "-q", "--detach", revision)
    require(git_at(directory, "rev-parse", "HEAD").decode().strip() == revision, "wrong source revision")


def receiver_sources(stage):
    sources = {}
    for directory, children, files in stage.walk():
        children[:] = [child for child in children if child != ".lake" and
                       (directory != stage or child != ".family003")]
        for name in files:
            if name.endswith(".lean"):
                path = directory / name
                sources[path.relative_to(stage).as_posix()] = sha256(path)
    return sources


def receiver_configuration(stage):
    return {name: sha256(stage / name) for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}


def module_path(libraries, name):
    return libraries[name.split(".", 1)[0]] / (name.replace(".", "/") + ".lean")


def source_closure(libraries):
    """Inventory the reviewed Lean source dependencies before asking Lake to build them."""
    todo, seen = [PROOF_MODULE], {}
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        data = module_path(libraries, module).read_bytes()
        seen[module] = hashlib.sha256(data).hexdigest()
        for imports in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)",
                                  data.decode("utf-8"), re.MULTILINE):
            for dep in imports.partition("--")[0].split():
                if dep == "all":
                    continue
                root = dep.split(".", 1)[0]
                require(root in {*libraries, "Lean", "Mathlib"}, f"unregistered import {dep} in {module}")
                if root in libraries:
                    todo.append(dep)
    return dict(sorted(seen.items()))


def replay_config(stage, out):
    work = stage / ".family003"
    work.mkdir()
    upstream = work / "upstream"
    checkout(upstream, "https://github.com/openai/math.git", OPENAI, (
        "/lean/OAI/NumberTheory/DirichletL/", *(f"/lean/patches/{name}-lean4341.patch" for name in PACKAGES),
        "/lean/lakefile.lean",
        "/lean/lake-manifest.json", "/lean/lean-toolchain"))
    manifest_file = upstream / "lean/lake-manifest.json"
    manifest = json.loads(manifest_file.read_text())
    packages = {p['name'].strip('«»'): p for p in manifest['packages']}
    require(packages['mathlib']['rev'] == ORIGINAL_MATHLIB and
            (upstream / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.1',
            "upstream epoch differs from the reviewed release")
    libraries = {"OAI": upstream / "lean"}
    pinned = {}
    for name, root in PACKAGES.items():
        package = packages[name]
        dest = work / name
        checkout(dest, package["url"], package["rev"])
        patch = upstream / "lean/patches" / f"{name}-lean4341.patch"
        git_at(dest, "apply", "--index", "--whitespace=nowarn", str(patch))
        git_at(dest, "apply", "--check", "--reverse", str(patch))
        libraries[root] = dest
        pinned[name] = {"url": package["url"], "revision": package["rev"], "patch_sha256": sha256(patch),
                        "patched_tree": git_at(dest, "write-tree").decode().strip()}
    mods = source_closure(libraries)
    # Keep the receiver's manifest, mathlib cache and build directory. Use a
    # separate Lake file so the receiver's frozen configuration stays verifiable.
    config = stage / "family003.toml"
    text = (stage / "lakefile.toml").read_text()
    for root, directory in libraries.items():
        text += (f'\n[[lean_lib]]\nname = "{root}"\nsrcDir = "{directory.relative_to(stage).as_posix()}"\n'
                 '[lean_lib.leanOptions]\nautoImplicit = false\n')
    config.write_text(text)
    record = {"repository": "openai/math", "revision": OPENAI,
        "original_mathlib": ORIGINAL_MATHLIB, "replay_mathlib": MATHLIB, "manifest_sha256": sha256(manifest_file),
        "lakefile_sha256": sha256(config), "module": PROOF_MODULE, "source_modules": list(mods),
        "source_sha256": mods, "dependencies": pinned}
    save(out / "upstream.json", record)
    return config, libraries, record


def verify_replay_sources(stage, config, libraries, record):
    upstream = libraries["OAI"].parent
    require(git_at(upstream, "rev-parse", "HEAD").decode().strip() == OPENAI,
            "OpenAI checkout changed during replay")
    require(sha256(config) == record["lakefile_sha256"] and
            sha256(upstream / "lean/lake-manifest.json") == record["manifest_sha256"] and
            (upstream / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
            "replay configuration or upstream pin changed")
    for name, root in PACKAGES.items():
        dependency = record["dependencies"][name]
        directory = libraries[root]
        require(git_at(directory, "rev-parse", "HEAD").decode().strip() == dependency["revision"] and
                git_at(directory, "write-tree").decode().strip() == dependency["patched_tree"] and
                sha256(upstream / "lean/patches" / f"{name}-lean4341.patch") == dependency["patch_sha256"],
                f"patched dependency changed during replay: {name}")
    for module, digest in record["source_sha256"].items():
        require(sha256(module_path(libraries, module)) == digest, f"compiled upstream source changed: {module}")
    require(git_at(stage / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip() == MATHLIB,
            "receiver mathlib revision changed during replay")


def qualify(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    ident = identity()
    receipt = out.parent / "s3-source.json"
    receiver_digest = sha256(receipt)
    original = json.loads(receipt.read_text())
    require(not (stage / ".family003").exists(), "upstream working directory already exists")
    require(original["head"] == ident["head"] and original["sources"] == receiver_sources(stage),
            "receiver source inventory mismatch")
    require(not any((stage / ".lake/build").rglob("*.olean")), "unexpected prebuilt project modules")
    pins = receiver_configuration(stage)
    compiler = toolchain(stage, out)
    config, libraries, record = replay_config(stage, out)
    upstream_digest = sha256(out / "upstream.json")
    run(stage, out, "openai-nonvanishing", ["lake", "--file", config.name, "--fail-fast", "build",
                                          "+" + PROOF_MODULE + ":olean"])
    driver_module = CONT + "Family003ReceiverImports"
    driver = stage / (driver_module.replace(".", "/") + ".lean")
    require(not driver.exists(), "receiver driver already exists")
    driver.write_text(f"import {RECEIVER}\nimport {CLOSED_RECEIVER}\n")
    try:
        build_module(stage, out, driver_module)
    finally:
        driver.unlink()
    proof = out / "Family003Selector.lean"
    proof.write_text(PROBE)
    obj = out / "Family003Selector.olean"
    log = run(stage, out, "composed-selector", ["lake", "env", "lean", "-j1", f"--root={out}",
                                              "-o", str(obj), str(proof)]).read_text()
    axioms = {name: parse_axiom_report(name, log) for name in (PROOF, TARGET, QUADRATIC, POPULATION, CLOSED)}
    require(all(names is not None for names in axioms.values()), "missing theorem or nonstandard axioms")
    verify_replay_sources(stage, config, libraries, record)
    require(original["sources"] == receiver_sources(stage) and pins == receiver_configuration(stage),
            "receiver sources or configuration changed during replay")
    require(sha256(receipt) == receiver_digest and sha256(out / "upstream.json") == upstream_digest and
            proof.read_text() == PROBE, "proof or source receipt changed during replay")
    require(run(stage, out, "compiler-after", ["lean", "--version"]).read_text().strip() == compiler,
            "receiver compiler changed during replay")
    save(out / "family003-selector.json", {**ident, "receiver_source_receipt_sha256": receiver_digest,
         "upstream_receipt_sha256": upstream_digest, "receiver_configuration_sha256": pins, "source_commit": OPENAI, "compiler": compiler,
         "mathlib": MATHLIB, "roots": axioms, "proof_sha256": sha256(proof),
         "composed_olean_sha256": sha256(obj)})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    qualify(args.stage.resolve(), args.out.resolve())
