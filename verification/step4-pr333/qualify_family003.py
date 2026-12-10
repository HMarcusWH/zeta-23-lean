"""Replay OpenAI's Dirichlet 7/8 proof with the arithmetic selectors and closed endpoint."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from closure_successor import sha256
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from qualify_shared import MATHLIB, toolchain
from s3_direct import CONT, HERE, build_module, git, identity, run, save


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
# These values were read from the pinned upstream manifest and exact patch
# blobs, rather than inferred from package names or a mutable default branch.
DEPENDENCY_PINS = {
    "PrimeNumberTheoremAnd": {
        "url": "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git",
        "revision": "c39a751132c88b6e8080b74c74023fd95b3d8be0",
        "patch_sha256": "0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82",
    },
    "rellich-kondrachov": {
        "url": "https://github.com/abenenson/rellich-kondrachov.git",
        "revision": "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23",
        "patch_sha256": "0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8",
    },
}
EXPECTED = HERE / "expected/Family003Expected.lean"
EXPECTED_BASE = "35de178dbbca5700ec884f368ec7849075a296fe"
EXPECTED_IMPORTS = (
    "Zeta23Arithmetic.New.Data.Different",
    "Zeta23.Step4Compression.Weighted.S1.Targets",
)
EXPECTED_ROOTS = (
    (PROOF, "Nonvanishing"),
    (TARGET, "LinearSelector"),
    (QUADRATIC, "QuadraticSelector"),
    (CLOSED, "ClosedPopulations"),
    (POPULATION, "RestrictedPopulations"),
)
EXACT_MARKER = "FAMILY003_EXACT_TYPE_PASS "
PROBE = f"""import Family003Expected
import {PROOF_MODULE}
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


def exact_type_probe():
    checks = []
    for root, name in EXPECTED_ROOTS:
        expected = "Step4Family003Expected." + name
        check = challenge(root, expected)
        marker = f'  Lean.logInfo "{MARKER}"'
        require(check.count(marker) == 1, "unexpected rigid comparison template")
        checks.append(f"example : {expected} := @{root}\n" +
                      check.replace(marker, f'  Lean.logInfo "{EXACT_MARKER}{root}"'))
    return "\n".join(checks)


def stock_reports(log):
    reported = [line.partition(EXACT_MARKER)[2].strip()
                for line in log.splitlines() if EXACT_MARKER in line]
    require(Counter(reported) == Counter(root for root, _ in EXPECTED_ROOTS),
            "incomplete or duplicated Family 003 exact-type comparison")
    axioms = {root: parse_axiom_report(root, log) for root, _ in EXPECTED_ROOTS}
    require(all(names is not None for names in axioms.values()),
            "missing theorem or nonstandard axioms")
    return axioms


def expected_source():
    for module in EXPECTED_IMPORTS:
        path = module.replace(".", "/") + ".lean"
        require(git("show", f"HEAD:{path}") == git("show", f"{EXPECTED_BASE}:{path}"),
                "changed independent statement definitions: " + path)
    data = EXPECTED.read_bytes()
    require(re.findall(r"^import ([\w.]+)$", data.decode(), re.M) == list(EXPECTED_IMPORTS),
            "unexpected expected-statement imports")
    return data


def lean_with_receipts(out, *args):
    # Positional arguments keep paths out of shell program text. The expected
    # fixture and composed object live outside the authenticated receiver stage.
    return ["lake", "env", "bash", "-c",
            'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', "_", str(out), *args]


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


def fetch_upstream(stage):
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
        expected = DEPENDENCY_PINS[name]
        patch = upstream / "lean/patches" / f"{name}-lean4341.patch"
        require(package["url"] == expected["url"] and package["rev"] == expected["revision"]
                and sha256(patch) == expected["patch_sha256"],
                "upstream dependency identity differs from the reviewed release: " + name)
        dest = work / name
        checkout(dest, package["url"], package["rev"])
        git_at(dest, "apply", "--index", "--whitespace=nowarn", str(patch))
        git_at(dest, "apply", "--check", "--reverse", str(patch))
        libraries[root] = dest
        pinned[name] = {"url": package["url"], "revision": package["rev"], "patch_sha256": sha256(patch),
                        "patched_tree": git_at(dest, "write-tree").decode().strip()}
    mods = source_closure(libraries)
    record = {"repository": "openai/math", "revision": OPENAI,
        "tree": git_at(upstream, "rev-parse", "HEAD^{tree}").decode().strip(),
        "original_toolchain": "leanprover/lean4:v4.34.1",
        "original_mathlib": ORIGINAL_MATHLIB, "replay_mathlib": MATHLIB,
        "manifest_sha256": sha256(manifest_file), "module": PROOF_MODULE,
        "source_modules": list(mods), "source_sha256": mods, "dependencies": pinned,
        "source_count": len(mods),
        "source_counts_by_library": dict(sorted(Counter(m.split(".", 1)[0] for m in mods).items())),
        "proof_acceptance": False}
    return libraries, record


def replay_config(stage, out):
    libraries, record = fetch_upstream(stage)
    # Keep the receiver's manifest, mathlib cache and build directory. Use a
    # separate Lake file so the receiver's frozen configuration stays verifiable.
    config = stage / "family003.toml"
    text = (stage / "lakefile.toml").read_text()
    for root, directory in libraries.items():
        text += (f'\n[[lean_lib]]\nname = "{root}"\nsrcDir = "{directory.relative_to(stage).as_posix()}"\n'
                 '[lean_lib.leanOptions]\nautoImplicit = false\n')
    config.write_text(text)
    record["lakefile_sha256"] = sha256(config)
    save(out / "upstream.json", record)
    return config, libraries, record


def verify_upstream_sources(libraries, record):
    upstream = libraries["OAI"].parent
    require(git_at(upstream, "rev-parse", "HEAD").decode().strip() == OPENAI,
            "OpenAI checkout changed during replay")
    require(sha256(upstream / "lean/lake-manifest.json") == record["manifest_sha256"] and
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
    require(source_closure(libraries) == record["source_sha256"], "upstream import closure changed")


def verify_replay_sources(stage, config, libraries, record):
    require(sha256(config) == record["lakefile_sha256"], "replay configuration or upstream pin changed")
    verify_upstream_sources(libraries, record)
    require(git_at(stage / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip() == MATHLIB,
            "receiver mathlib revision changed during replay")


def rehearse_sources(stage, out):
    """Authenticate release sources only; never manufacture a proof receipt."""
    require(not (stage / ".family003").exists(), "upstream working directory already exists")
    stage.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    libraries, record = fetch_upstream(stage)
    verify_upstream_sources(libraries, record)
    save(out / "upstream.json", record)
    receipt = {**identity(), "status": "PASS_SOURCE_REHEARSAL_ONLY",
        "upstream_receipt_sha256": sha256(out / "upstream.json"),
        "qualifier_sha256": sha256(Path(__file__)),
        "source_count": record["source_count"],
        "source_counts_by_library": record["source_counts_by_library"],
        "stock_exact_types_and_axioms": "NOT_RUN", "dependency_closure": "NOT_RUN",
        "independent_repeat": "NOT_RUN", "alternate_kernel": "NOT_RUN",
        "proof_acceptance": False, "proof_authority": False, "canonical_admission": False}
    save(out / "family003-source-only.json", receipt)
    print(json.dumps(receipt, sort_keys=True), flush=True)


def qualify(stage, out, *, source_receipt=None):
    out.mkdir(parents=True, exist_ok=True)
    ident = identity()
    receipt = out.parent / "s3-source.json"
    receiver_digest = sha256(receipt)
    if source_receipt is None:
        original = json.loads(receipt.read_text())
        overlay_receipt = {}
    else:
        from paper_stage_compatibility import exercise, load
        original, binding = exercise(receipt, source_receipt, ident)
        overlay_receipt = {"receiver_source_compatibility": binding}
    require(not (stage / ".family003").exists(), "upstream working directory already exists")
    require(original["head"] == ident["head"] and original["sources"] == receiver_sources(stage),
            "receiver source inventory mismatch")
    require(not any((stage / ".lake/build").rglob("*.olean")), "unexpected prebuilt project modules")
    pins = receiver_configuration(stage)
    compiler = toolchain(stage, out)
    fixture_source = expected_source()
    fixture_digest = hashlib.sha256(fixture_source).hexdigest()
    config, libraries, record = replay_config(stage, out)
    upstream_digest = sha256(out / "upstream.json")
    effective_config = config
    if source_receipt is not None:
        rellich = load("rellich")
        effective_config = rellich.prepare(stage, out, config, libraries, record, ident)
        (out / "family003-original.toml").write_bytes(config.read_bytes())
        (out / "family003-effective.toml").write_bytes(effective_config.read_bytes())
    run(stage, out, "openai-nonvanishing", ["lake", "--file", effective_config.name, "--fail-fast", "build",
                                          "+" + PROOF_MODULE + ":olean"])
    driver_module = CONT + "Family003ReceiverImports"
    driver = stage / (driver_module.replace(".", "/") + ".lean")
    require(not driver.exists(), "receiver driver already exists")
    driver.write_text("".join(f"import {m}\n" for m in (*EXPECTED_IMPORTS, RECEIVER, CLOSED_RECEIVER)))
    try:
        build_module(stage, out, driver_module)
    finally:
        driver.unlink()
    fixture = out / "Family003Expected.lean"
    fixture.write_bytes(fixture_source)
    fixture_obj = out / "Family003Expected.olean"
    run(stage, out, "independent-expected-types", ["lake", "env", "lean", "-j1", f"--root={out}",
                                                  "-o", str(fixture_obj), str(fixture)])
    proof = out / "Family003Selector.lean"
    composed_probe = PROBE + exact_type_probe()
    proof.write_text(composed_probe)
    obj = out / "Family003Selector.olean"
    log_path = run(stage, out, "composed-selector", lean_with_receipts(out, "-j1", f"--root={out}",
                                                                     "-o", str(obj), str(proof)))
    axioms = stock_reports(log_path.read_text())
    verify_replay_sources(stage, config, libraries, record)
    if source_receipt is not None:
        require(exercise(receipt, source_receipt, ident) == (original, binding),
                "effective Family003 receiver receipt changed")
        external = rellich.verify(stage, out, config, libraries, record, ident)
        require(sha256(out / "family003-original.toml") == external["original_config_sha256"]
                and sha256(out / "family003-effective.toml") == external["effective_config_sha256"],
                "archived Family003 Lake configurations changed")
        overlay_receipt["external_compatibility_receipt_sha256"] = sha256(out / "external-compatibility.json")
    require(original["sources"] == receiver_sources(stage) and pins == receiver_configuration(stage),
            "receiver sources or configuration changed during replay")
    require(sha256(receipt) == receiver_digest and sha256(out / "upstream.json") == upstream_digest and
            proof.read_text() == composed_probe and EXPECTED.read_bytes() == fixture_source and
            fixture.read_bytes() == fixture_source,
            "proof, expected statement, or source receipt changed during replay")
    require(run(stage, out, "compiler-after", ["lean", "--version"]).read_text().strip() == compiler,
            "receiver compiler changed during replay")
    save(out / "family003-selector.json", {**ident, **overlay_receipt, "receiver_source_receipt_sha256": receiver_digest,
         "upstream_receipt_sha256": upstream_digest, "receiver_configuration_sha256": pins, "source_commit": OPENAI, "compiler": compiler,
         "mathlib": MATHLIB, "roots": axioms, "proof_sha256": sha256(proof),
         "composed_olean_sha256": sha256(obj), "exact_type_roots": list(EXPECTED_ROOTS),
         "expected_source_base": EXPECTED_BASE, "expected_source_sha256": fixture_digest,
         "expected_olean_sha256": sha256(fixture_obj), "stock_log_sha256": sha256(log_path),
         "qualifier_sha256": sha256(Path(__file__)),
         "status": "PASS_STOCK_EXACT_TYPES_AND_AXIOMS_PROVISIONAL",
         "dependency_closure": "NOT_RUN", "independent_repeat": "NOT_RUN", "alternate_kernel": "NOT_RUN",
         "proof_acceptance": False, "proof_authority": False, "canonical_admission": False})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--source-only", action="store_true",
                     help="authenticate the pinned upstream import closure without running Lean")
    cli.add_argument("--source-receipt", type=Path,
                     help="use both reviewed stage-only compatibility transformations in compact proof replay")
    args = cli.parse_args()
    if args.source_only:
        require(args.source_receipt is None, "source-only rehearsal retains the original frozen upstream source")
        rehearse_sources(args.stage.resolve(), args.out.resolve())
    else:
        qualify(args.stage.resolve(), args.out.resolve(),
                source_receipt=args.source_receipt.resolve() if args.source_receipt else None)
