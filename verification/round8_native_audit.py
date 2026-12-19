"""Additional Round 8 gates before and after the two frozen native drivers."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PROFILES = {
    "foundations": ("round8-native-20261214", "FOUNDATIONS_REGISTRY.json", "round8-native"),
    "continuation": ("round8-native-continuation-20261214", "CONTINUATION_REGISTRY.json",
                     "round8-continuation"),
}
SCHEMA = "ROUND8_INDEPENDENT_NATIVE_AUDIT_V1"
REPORT = re.compile(r"'([\w.']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")
ERROR = re.compile(r"(?m)^[^\n]*?\berror(?:\([^()\r\n]+\)|\[[^\]\r\n]+\])?:", re.I)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def profile(name):
    folder, registry, prefix = PROFILES[name]
    base = ROOT / "verification" / folder
    spec = importlib.util.spec_from_file_location("verify_" + name, base / f"verify_{name}.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver, base / registry, prefix


def parse_axioms(log, names):
    records = {}
    rest = log.strip()
    while rest:
        match = REPORT.match(rest)
        require(match, "unexpected text or incomplete axiom report")
        name, body = match.groups()
        require(name not in records, "duplicate report for " + name)
        values = [] if body is None else [x.strip() for x in body.split(",")]
        require(len(set(values)) == len(values) and
                set(values) <= {"propext", "Classical.choice", "Quot.sound"},
                "duplicate, empty or forbidden axiom for " + name)
        records[name] = values
        rest = rest[match.end():]
        require(not rest or rest[0].isspace(), "unseparated axiom reports")
        rest = rest.lstrip()
    require(len(names) == len(records) and set(names) == records.keys(), "axiom scope differs")
    return records


def check_rejection(driver, log, filename, line, theorem, code):
    # The original validator remains mandatory, including its resource and setup checks.
    driver.validate_negative_diagnostic(log, filename, line, theorem, code)
    require(len(ERROR.findall(log)) == 1, "expected exactly one Lean error")
    match = re.fullmatch(
        re.escape(filename) + rf":{line}:2: error: Type mismatch\n"
        r"  " + re.escape(theorem) + r"(?![\w'.])[^\n]*(?:\n  [^\n]*)*"
        r"\nhas type\n((?:  [^\n]*\n)+)but is expected to have type\n((?:  [^\n]*(?:\n|$))+)",
        log.strip())
    require(match and all(s.strip() for s in match.groups()) and
            match[1].strip() != match[2].strip(), "wrong or incomplete application diagnostic")


def check_bindings(driver, root, roots):
    code = {}
    for row in roots:
        for path in (row["source"], row["fixture"]):
            if path not in code:
                code[path] = driver.strip_comments_and_strings((root / path).read_text())
        short = re.escape(row["name"].rsplit(".", 1)[-1]) + r"(?![\w'])"
        require(re.search(r"\b(?:lemma|theorem|instance)\s+(?:[\w'.]+\.)?" + short,
                          code[row["source"]]), "missing declaration in " + row["source"])
        examples = re.findall(r"(?ms)^example\b.*?(?=^\S|\Z)", code[row["fixture"]])
        require(any(re.search(r"(?<![\w'])" + short, ex.partition(":=")[2]) for ex in examples),
                "missing typed consumer of " + row["name"])


def check_order(driver, data, sources, prepared):
    order = driver.module_order(data, sources)
    require(prepared["sources"] == sources and prepared["module_order"] == order,
            "prepared imports or module order differ")
    return order + [row["path"] for row in data["fixtures"]]


def check_objects(paths, objects, stage, driver):
    require(len(paths) == len(objects) and set(paths) == objects.keys(), "object inventory differs")
    for path in paths:
        obj = stage / ".lake/build/lib/lean" / Path(path).with_suffix(".olean")
        require(driver.sha(obj) == objects[path], "object hash differs for " + path)


def check_logs(driver, data, result, out, paths):
    commands = {c["label"]: c for c in result["commands"]}
    require(len(commands) == len(result["commands"]), "duplicate command")
    require([c["command"][-1] for c in result["commands"] if c["label"].startswith("compile-")]
            == paths, "compiled path order differs")

    def read(label, exit_code):
        row = commands[label]
        log = driver.inside(out, row["log"])
        require(row["exit_code"] == row["expected_exit_code"] == exit_code and
                driver.sha(log) == row["log_sha256"], "invalid log for " + label)
        return log.read_text()

    require(parse_axioms(read("axioms", 0), [r["name"] for r in data["roots"]])
            == result["axioms"], "recorded axioms differ")
    negative = (driver.selected_negative_consumers(data) if hasattr(driver, "selected_negative_consumers")
                else driver.NEGATIVE_CONSUMERS)
    require(negative.keys() == result["semantic_negative_controls"].keys() and
            len(negative) == result["semantic_negative_control_count"], "negative scope differs")
    for label, (theorem, text) in negative.items():
        name = label.replace("-", "_") + ".lean"
        line = next(i for i, s in enumerate(text.splitlines(), 1) if s.lstrip().startswith("exact "))
        require((out / name).read_text() == text and commands[label]["command"][-1] == name,
                "negative source differs")
        check_rejection(driver, read(label, 1), name, line, theorem, commands[label]["exit_code"])


def origin_probe(data):
    imports = ["import Lean"] + ["import " + x["path"][:-5].replace("/", ".")
                                 for x in data["modules"]]
    code = """
open Lean Elab Command

private def checkNativeOrigin (decl expected : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? decl | throwError "missing origin {decl}"
  let some actual := env.header.moduleNames[idx.toNat]? | throwError "bad origin {decl}"
  unless actual == expected do
    throwError "origin mismatch for {decl}, got {actual}, expected {expected}"
"""
    checks = ["run_cmd checkNativeOrigin `" + r["name"] + " `" + r["source"][:-5].replace("/", ".")
              for r in data["roots"]]
    return "\n".join(imports + [code] + checks) + "\n"


def audit(name, phase, temporary):
    driver, registry, prefix = profile(name)
    stage, out = (temporary / (prefix + suffix) for suffix in ("-stage", "-evidence"))
    raw = driver.read_json(registry)
    data = driver.validate_registry(raw, raw["baseline"])
    prepared = driver.read_json(out / "preparation.json")
    require(prepared["registry"] == str(registry) and prepared["registry_sha256"] == driver.sha(registry)
            and prepared["stage"] == str(stage) and prepared["source_root"] == str(ROOT)
            and prepared["repo"] == str(ROOT), "unexpected preparation paths or registry")
    sources = driver.authenticate_source(ROOT, data)
    require(sources == driver.authenticate_source(stage, data), "stage sources differ")
    paths = check_order(driver, data, sources, prepared)
    check_bindings(driver, stage, data["roots"])
    if phase == "prepare":
        return
    result = driver.read_json(out / "result.json")
    require(result["status"] == "PASS" and result["proof_acceptance"] is False
            and result["context"] == prepared["context"] and result["sources"] == sources
            and result["registry_sha256"] == driver.sha(registry), "invalid native result")
    check_objects(paths, result["objects_sha256"], stage, driver)
    check_logs(driver, data, result, out, paths)
    runtime = temporary / "round8-runtime/lean-4.33.0-rc2-linux"
    for binary in ("lean", "lake"):
        require(driver.sha(runtime / "bin" / binary) == result["runtime"][binary + "_sha256"],
                "runtime changed for " + binary)
    probe = stage / "Round8NativeOrigins.lean"
    probe.write_text(origin_probe(data))
    shutil.copyfile(probe, out / probe.name)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))
           and k != "ELAN_TOOLCHAIN"}
    env.update(PATH=str(runtime / "bin") + os.pathsep + env.get("PATH", ""),
               LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="2", LAKE_ARTIFACT_CACHE="false")
    log = out / "native-origins.log"
    with log.open("wb") as stream:
        subprocess.run([runtime / "bin/lake", "env", "lean", probe.name], cwd=stage, env=env,
                       timeout=600, stdout=stream, stderr=subprocess.STDOUT, check=True)
    driver.write_json(out / "native-audit.json", {
        "schema": SCHEMA, "status": "PASS", "proof_acceptance": False,
        "head": prepared["context"]["head"], "profile": name, "roots": len(data["roots"]),
        "objects": len(paths), "origins_sha256": driver.sha(probe), "log_sha256": driver.sha(log),
        "auditor_sha256": driver.sha(Path(__file__)), "result_sha256": driver.sha(out / "result.json")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("phase", choices=("prepare", "verify"))
    parser.add_argument("temporary", type=Path)
    args = parser.parse_args()
    audit(args.profile, args.phase, args.temporary.resolve())
