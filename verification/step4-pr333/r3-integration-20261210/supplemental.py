#!/usr/bin/env python3
"""Route the reviewed R3 comparisons through the existing supplemental phases."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
R2 = HERE.parent / "r2-integration-20261210"
REGISTRY = HERE / "SUPPLEMENTAL_ROOTS.json"
S3 = HERE.parent / "r3-s3-followup-20261210"
REGISTRY_SHA256 = "861cb5ff451f2ef0f5df5b28302223740080d56e3d47b9ecd5e6b67cc7414b3e"
REGISTRY_SCHEMA = "STEP4_R3_SUPPLEMENTAL_ROOTS_V1"
RELATIVE_PERIOD_SCHEMA = "STEP4_R3_RELATIVE_PERIOD_ROOTS_V1"
RELATIVE_PERIOD_FREEZE = "23988269bb14f02d1c371e0d073f545d31c6387b"
RELATIVE_PERIOD_FIXTURE = "verification/step4-pr333/expected/RelativePeriodCompletionExpected.lean"
RELATIVE_PERIOD_FIXTURE_BLOB = "c24fabe6797aba61199cf25fc00b22930e9ee404"
RELATIVE_PERIOD_SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/RelativePeriodCompletion.lean"
SELECTED_ENDPOINT_SCHEMA = "STEP4_R3_SELECTED_ENDPOINT_COMPLETION_ROOTS_V1"
ALTERNATIVE_GWIN_SCHEMA = "STEP4_R3_ALTERNATIVE_GWIN_ROOTS_V1"
SELECTED_TERMINAL_SCHEMA = "STEP4_R3_SELECTED_ENDPOINT_TERMINAL_ROOTS_V1"
SELECTED_ORIGIN_LOCK = HERE.parent / "r3-selected-endpoint-completion-20261210/SELECTED_REQUIRED_ORIGINS.json"
SELECTED_ORIGIN_LOCK_SHA256 = "a31af90988257ae615e775ceeb533f3366a204efce3f99d34944ace24608456e"
# Paper covolume and normalization, run 48708715345. Preserve the reviewed lock
# and bind the one subsequent proof edit in the same module as the selected origin.
M48_TRANSITION = {
    "schema": "STEP4_R3_SELECTED_M48_ORIGIN_TRANSITION_V1",
    "predecessor": "99868b101f229caae4bf362667a40818163ebdc4",
    "path": "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48HybridNormalization.lean",
    "before": {"blob": "596c73a843edd797c7b4732820fb5423bc47d428",
               "sha256": "3648c8c8bc2452e006fc8fbbeedfed08f9467161ef32002e9f9536b9cf3e608a"},
    "after": {"blob": "ca52ae63f409ad787097c2b679bb3d65135076d1",
              "sha256": "b22a15e6c29f5999fa81c4bbd61ae4e54a8e2216454d90c22ebbfd69304c2cfa"},
}
S4_DISCOUNTED_TERMINAL_SCHEMA = "STEP4_R3_S4_DISCOUNTED_TERMINAL_ROOTS_V1"
TERMINAL_ROOTS = {
    SELECTED_TERMINAL_SCHEMA: (
        "Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedEndpointTerminal",
        "Zeta23Arithmetic.Research.Step4Compression.S34Plus.riemannHypothesis_s34plus_selected_endpoint"),
    S4_DISCOUNTED_TERMINAL_SCHEMA: (
        "Zeta23Arithmetic.Research.Step4Compression.S4.WholeSourceTerminal",
        "Zeta23Arithmetic.Research.Step4Compression.S4.riemannHypothesis_s4_discounted_whole_source"),
}
CENTRAL = {
    "STEP4_R3_CENTRAL_COMPLETION_ROOTS_V1": (
        HERE.parent / "r3-central-completion-20261210/CENTRAL_COMPLETION_ROOTS.json",
        "7f4d6cdf56a18e6173a21da94a54ba5e6dd6065e32642a9f758967c868269491", 7,
        ("r3-central-scalar", "r3-central-selected", "r3-central-whole")),
    SELECTED_ENDPOINT_SCHEMA: (
        HERE.parent / "r3-selected-endpoint-completion-20261210/SELECTED_ENDPOINT_COMPLETION_ROOTS.json",
        "3a34a6a3d543a650ce60714210751aaa37f47eaac7222ced268a53fbfb10d5f5", 2,
        ("r3-actual-selected-endpoint-completion",)),
    SELECTED_TERMINAL_SCHEMA: (
        HERE.parent / "r3-selected-endpoint-terminal-20261210/ROOTS.json",
        "063a731da762041211e0b24b9962465ac6d7aa0eb3516ce15abf05d01121a00f", 1,
        ("r3-actual-selected-endpoint-terminal",)),
    RELATIVE_PERIOD_SCHEMA: (
        HERE.parent / "r3-relative-period-20261210/RELATIVE_PERIOD_ROOTS.json",
        "c9da4c72302f7be3e8314d4aaa01fd5a94d9fd414ba08ebc0c3e0cccfc76011d", 3,
        ("r3-relative-period-support",)),
    S4_DISCOUNTED_TERMINAL_SCHEMA: (
        HERE.parent / "r3-s4-whole-source-terminal-20261210/ROOTS.json",
        "3225600d1d2e822633883ef97517d95924244303fa6c80f00ce5081ee6e12c76", 6, ("r3-s4-whole-source-terminal",)),
    "STEP4_R3_S4_DISCOUNTED_COMPLETION_ROOTS_V1": (
        HERE.parent / "r3-s4-discounted-completion-20261210/ROOTS.json",
        "01a3a87713fd3c3695a6756ddf0adfa6c555648c57ce55ebe85e0ed4a37a06da", 1,
        ("r3-s4-discounted-completion",)),
    ALTERNATIVE_GWIN_SCHEMA: (
        HERE.parent / "r3-gwin-alternative-20261210/ROOTS.json",
        "5cdddbff6d6acfd0a1d36bf5b8667d511264e7275c47e7752f12031d349a643b", 3,
        ("r3-08-alternative-gwin-prime-power",)),
}
ACTIVATION = HERE / "ROUND3_ACTIVE_SCOPES.json"
ACTIVATION_SCHEMA = "STEP4_R3_SUPPLEMENTAL_CAMPAIGN_V1"
R2_ACTIVATION_SCHEMA = "STEP4_R2_SUCCESSOR_SUPPLEMENTAL_CAMPAIGN_V1"
MIXED_ACTIVATION_SCHEMA = "STEP4_R2_R3_SUCCESSOR_SUPPLEMENTAL_CAMPAIGN_V1"
R2_SUCCESSOR = HERE / "R2_SUCCESSOR_SOURCE_BINDING.json"
R2_SUCCESSOR_SCHEMA = "STEP4_R2_SUCCESSOR_SOURCE_BINDINGS_V2"
R2_SUCCESSOR_SHA256 = "0fc3ba56b233af80dce4334cf8e38495ede81b3d5322965e3a0ccb730c3cd229"
MIXED_CAMPAIGN = "r2-r3-successor"
MIXED_REGISTRY_DIGESTS = {"r2-successor": R2_SUCCESSOR_SHA256, "r3": REGISTRY_SHA256}
COMMIT = re.compile(r"[0-9a-f]{40}")
LANE_COUNTS = {"R3-01": 7, "R3-02": 12, "R3-03": 16, "R3-04": 15,
               "R3-05": 17, "R3-06": 9, "R3-07": 8, "R3-08": 6}

sys.path.insert(0, str(R2))
import generate_probes as probes
R2_VALIDATE = probes.validate_registry


def validated_registry(record, repo, *, check_files=True):
    if record.get("schema") == R2_SUCCESSOR_SCHEMA:
        exact = r2_successor_registry(repo, check_files=check_files)
        probes.require(record == exact, "Round 2 successor registry differs from its reviewed source binding")
        return record
    if record.get("schema") in CENTRAL:
        _, exact = central_registry(record["schema"], repo, check_files=check_files)
        probes.require(record == exact, "central scope registry differs from its reviewed source")
        return record
    probes.require(record.get("schema") == REGISTRY_SCHEMA, "unexpected Round 3 registry schema")
    raw = json.dumps(record, indent=2, ensure_ascii=False).encode() + b"\n"
    probes.require(hashlib.sha256(raw).hexdigest() == REGISTRY_SHA256,
                   "Round 3 registry differs from reviewed content")
    roots, fixtures, scopes = record["roots"], record["fixtures"], record["scopes"]
    probes.require(record["root_count"] == len(roots) == len({row["root"] for row in roots})
                   == len({row["id"] for row in roots}) == 90, "Round 3 comparison census")
    probes.require(probes.Counter(row["lane"] for row in roots) == LANE_COUNTS,
                   "Round 3 lane allocation")
    probes.require(len(fixtures) == len({row["module"] for row in fixtures}) == 37,
                   "Round 3 fixture alias census")
    probes.require(set(scopes) == {row["scope"] for row in roots}, "Round 3 scope census")
    by_path = {fixture["path"]: fixture for fixture in fixtures}
    probes.require(set(by_path) == {row["fixture"] for row in roots}, "Round 3 fixture census")
    for row in roots:
        probes.require(all(probes.NAME.fullmatch(row[field])
                           for field in ("root", "expected", "module", "fixture_module")),
                       "invalid Round 3 declaration/module name")
        probes.require(row["source"] == row["module"].replace(".", "/") + ".lean",
                       "Round 3 source-path mapping differs")
        probes.require(row["fixture_module"] == by_path[row["fixture"]]["module"],
                       "Round 3 fixture-path mapping differs")
        if check_files:
            probes.validate_binding(repo, row["source"], row["source_sha256"], row["source_blob"])
    if check_files:
        donor_aliases = {fixture["donor_module"] for fixture in fixtures}
        for fixture in fixtures:
            data = probes.validate_binding(repo, fixture["path"], fixture["sha256"], fixture["blob"])
            probes.require(not donor_aliases.intersection(probes.source_imports(data.decode())),
                           "fixture needs separately reviewed import routing: " + fixture["path"])
        for comparator in record["comparators"]:
            probes.validate_binding(repo, comparator["path"], comparator["sha256"])
    return record


def authenticate_relative_period_freeze(record, repo):
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])

    freeze = record["fixture_freeze"]
    probes.require(freeze == RELATIVE_PERIOD_FREEZE
                   and {row["fixture"] for row in record["roots"]} == {RELATIVE_PERIOD_FIXTURE}
                   and {row["source"] for row in record["roots"]} == {RELATIVE_PERIOD_SOURCE},
                   "relative-period original frozen inputs differ")
    git("merge-base", "--is-ancestor", freeze, "HEAD")
    frozen = git("rev-parse", freeze + ":" + RELATIVE_PERIOD_FIXTURE).decode().strip()
    probes.require(frozen == RELATIVE_PERIOD_FIXTURE_BLOB
                   and not git("ls-tree", freeze, "--", RELATIVE_PERIOD_SOURCE)
                   and git("show", freeze + ":" + RELATIVE_PERIOD_FIXTURE) == (repo / RELATIVE_PERIOD_FIXTURE).read_bytes(),
                   "relative-period fixture did not precede the exact source")


def authenticate_alternative_gwin_source(record, repo):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args],
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})

    freeze, donor = record["fixture_freeze"], record["checked_donor_commit"]
    rows = record["roots"]
    fixture_paths = {row["fixture"] for row in rows} | {record["fixture_provenance_path"]}
    paths = record["allowed_project_source_paths"]
    modules = [path.removesuffix(".lean").replace("/", ".") for path in paths]
    git("merge-base", "--is-ancestor", donor, "HEAD")
    probes.require(git("rev-parse", freeze + "^").decode().strip() == record["original_assignment_base"]
                   and git("rev-parse", donor + "^").decode().strip() == freeze
                   and git("rev-parse", donor + "^{tree}").decode().strip() == record["checked_donor_tree"]
                   and set(git("diff-tree", "--no-commit-id", "--name-status", "-r", freeze)
                           .decode().splitlines()) == {"A\t" + path for path in fixture_paths}
                   and not git("ls-tree", freeze, "--", *(row["source"] for row in rows)),
                   "alternative GWIN original donor tree or independent freeze differs")
    files = record["donor_source_bindings"]
    probes.require(set(files) == fixture_paths | set(paths) | {record["original_proposal_path"]},
                   "alternative GWIN donor binding census differs")
    source = {}
    for path, binding in files.items():
        source[path] = probes.validate_binding(repo, path, binding["sha256"], binding["blob"])
        for revision in ([freeze, donor, "HEAD"] if path in fixture_paths else [donor, "HEAD"]):
            probes.require(git("rev-parse", revision + ":" + path).decode().strip() == binding["blob"],
                           "alternative GWIN history differs at " + path)
    proposal = json.loads(source[record["original_proposal_path"]])
    original_roots = [(row["id"], row["root"], row["expected"]) for row in proposal["roots"]]
    required = set().union(*(row["dependency_policy"]["required_actual_inputs"] for row in rows))
    canonical_ids = {row["id"] for row in json.loads(REGISTRY.read_bytes())["roots"]}
    probes.require(proposal["schema"] == "PROPOSED_R3_GWIN_ROOTS_V1"
                   and proposal["fixture_freeze"] == freeze and proposal["allowed_project_modules"] == modules
                   and proposal["proposal_only"] is True and proposal["independent_supplier_admitted"] is False
                   and record["independent_supplier_admitted"] is False
                   and original_roots == [(row["archived_proposal_id"], row["root"], row["expected"])
                                         for row in rows]
                   and not canonical_ids.intersection(row["id"] for row in rows)
                   and all(row["source"] == proposal["candidate_module"].replace(".", "/") + ".lean"
                           and row["fixture_module"] == proposal["fixture_module"]
                           and row["dependency_policy"]["allowed_project_modules"] == modules for row in rows)
                   and set(proposal["required_actual_inputs"]) <= required,
                   "alternative GWIN archived policy or effective comparison IDs differ")


def selected_m48_binding(repo, frozen, *, check_files):
    """Reproduce the proof-only edit from the exact locked predecessor."""
    review = M48_TRANSITION
    probes.require(frozen == review["before"], "selected M48 origin preimage differs")
    if check_files:
        git = ["git", "--no-replace-objects", "-C", repo]
        prior = review["predecessor"]
        subprocess.run([*git, "merge-base", "--is-ancestor", prior, "HEAD"], check=True)
        path = review["path"]
        raw = subprocess.check_output([*git, "show", prior + ":" + path])
        original = b"          simp [retainedScaleExponent, hprice, if_neg hout]\n"
        repaired = b"          rw [retainedScaleExponent, hprice, ite_eq_right hout, sub_zero, Int.floor_zero]\n"
        probes.require(probes.blob(raw) == frozen["blob"] and probes.digest(raw) == frozen["sha256"]
                       and raw.count(original) == 1, "selected M48 predecessor source differs")
        effective = raw.replace(original, repaired)
        probes.require(probes.blob(effective) == review["after"]["blob"]
                       and probes.digest(effective) == review["after"]["sha256"],
                       "selected M48 proof transition differs")
    return dict(review["after"])


def authenticate_selected_origins(record, repo, catalog_digest, *, check_files):
    raw = SELECTED_ORIGIN_LOCK.read_bytes()
    probes.require(hashlib.sha256(raw).hexdigest() == SELECTED_ORIGIN_LOCK_SHA256,
                   "selected completion required-origin lock differs")
    lock = json.loads(raw)
    by_root = lock["by_root"]
    definitions = lock["definitions"]
    probes.require(lock["schema"] == "STEP4_R3_SELECTED_REQUIRED_ORIGINS_V1"
                   and lock["catalog_sha256"] == catalog_digest and lock["proof_acceptance"] is False
                   and set(record["scopes"]) == {lock["scope"]}
                   and set(by_root) == {row["id"] for row in record["roots"]}
                   and set(definitions) == set().union(*(set(row) for row in by_root.values())),
                   "selected completion required-origin scope differs")
    for row in record["roots"]:
        policy = row["dependency_policy"]
        origins = by_root[row["id"]]
        probes.require(len(origins) == 32 and set(origins) == set(policy["required_actual_inputs"])
                       and all(origins[name] == module for name, module in policy["required_origins"].items())
                       and all(definitions[name]["module"] == module for name, module in origins.items()),
                       "selected completion required declaration origins differ: " + row["id"])
        policy["required_origins"] = origins
    sources = {}
    for definition in definitions.values():
        path = definition["path"]
        binding = {key: definition[key] for key in ("blob", "sha256")}
        probes.require(path == definition["module"].replace(".", "/") + ".lean"
                       and sources.setdefault(path, binding) == binding,
                       "selected completion origin module/source identity differs")
    path = M48_TRANSITION["path"]
    sources[path] = selected_m48_binding(repo, sources.get(path), check_files=check_files)
    if check_files:
        relative = SELECTED_ORIGIN_LOCK.relative_to(repo).as_posix()
        entries = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "ls-tree", "-r", "-z",
                                           "HEAD", "--", relative, *sorted(sources)]).split(b"\0")
        expected = {f"100644 blob {item['blob']}\t{path}".encode() for path, item in sources.items()}
        expected.add(f"100644 blob {probes.blob(raw)}\t{relative}".encode())
        probes.require(set(entries) == expected | {b""}, "selected completion origin Git tree differs")
        texts = {path: probes.validate_binding(repo, path, item["sha256"], item["blob"]).decode().splitlines()
                 for path, item in sources.items()}
        for definition in definitions.values():
            lines = texts[definition["path"]]
            line = definition["line"]
            probes.require(0 < line <= len(lines) and lines[line - 1].strip() == definition["signature_start"],
                           "selected completion exact source declaration differs: " + definition["path"])
    record["selected_origin_source_bindings"] = sources


def authenticate_selected_terminal_origins(record, repo, *, check_files):
    _, completion = central_registry(SELECTED_ENDPOINT_SCHEMA, repo, check_files=check_files)
    aggregate, = (r for r in completion["roots"] if r["id"] == "R3-SELECTED-COMPLETION.02")
    terminal, = record["roots"]
    policy = terminal["dependency_policy"]
    base = aggregate["dependency_policy"]
    added = policy["required_origins"]
    inherited = base["required_origins"]
    sources = dict(completion["selected_origin_source_bindings"])
    added_sources = record["terminal_origin_sources"]
    probes.require(record["inherited_origin_root"] == aggregate["id"] and aggregate["root"] in added
                   and len(added) == 12 and len(inherited) == 32 and not added.keys() & inherited.keys()
                   and set(added) == set(policy["required_actual_inputs"])
                   and set(added_sources) == {m.replace(".", "/") + ".lean" for m in added.values()},
                   "selected terminal origin policy differs from the original aggregate route")
    for path, binding in added_sources.items():
        probes.require(sources.setdefault(path, binding) == binding,
                       "selected terminal changed a retained origin source: " + path)
        if check_files:
            data = probes.validate_binding(repo, path, binding["sha256"], binding["blob"])
            committed = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "show", "HEAD:" + path])
            probes.require(data == committed, "selected terminal origin source differs from HEAD: " + path)
    policy["required_origins"] = inherited | added
    policy["required_actual_inputs"] = sorted(policy["required_origins"])
    for field in ("forbidden_exact_additions", "forbidden_origins"):
        policy[field] = sorted(set(base[field]) | set(policy[field]))
    probes.require(not set(policy["forbidden_exact_additions"]) & policy["required_origins"].keys()
                   and not set(policy["forbidden_origins"]) & set(policy["required_origins"].values()),
                   "selected terminal has a required and forbidden origin input")
    record["selected_origin_source_bindings"] = sources


def central_registry(schema, repo, *, check_files=True):
    path, digest, count, scope_names = CENTRAL[schema]
    raw = path.read_bytes()
    probes.require(hashlib.sha256(raw).hexdigest() == digest, "central registry file bytes differ")
    record = json.loads(raw)
    roots = record["roots"]
    probes.require(record["schema"] == schema
                   and record["root_count"] == len(roots) == len({row["id"] for row in roots})
                   == len({row["root"] for row in roots}) == count,
                   "central comparison census differs")
    if "fixtures" not in record:
        fixtures = {}
        for row in roots:
            binding = {"path": row["fixture"], "module": row["fixture_module"],
                       "sha256": row["fixture_sha256"], "blob": row["fixture_blob"]}
            probes.require(fixtures.setdefault(binding["path"], binding) == binding,
                           "central literal fixture binding differs by root")
        record["fixtures"] = list(fixtures.values())
        donor = json.loads(REGISTRY.read_bytes())
        record["compiler"] = donor["compiler"]
        record["allowed_axioms"] = donor["allowed_axioms"]
        record["scopes"] = {scope: {"epoch": "compact", "execution_path": "EXISTING_SUPPLEMENTAL_DRIVER",
            "root_ids": [row["id"] for row in roots if row["scope"] == scope]} for scope in scope_names}
    probes.require(set(record["scopes"]) == set(scope_names) == {row["scope"] for row in roots},
                   "central scope census differs")
    fixtures = {item["path"]: item for item in record["fixtures"]}
    probes.require(set(fixtures) == {row["fixture"] for row in roots}
                   and len(fixtures) == len({item["module"] for item in fixtures.values()}),
                   "central independent fixture census differs")
    for row in roots:
        probes.require(row["source"] == row["module"].replace(".", "/") + ".lean"
                       and row["fixture_module"] == fixtures[row["fixture"]]["module"]
                       and row["proof_acceptance"] is False and row["original_unit_discharge"] == [],
                       "central source, fixture or scientific disposition differs")
        if check_files:
            probes.validate_binding(repo, row["source"], row["source_sha256"], row["source_blob"])
    if check_files:
        for item in fixtures.values():
            probes.validate_binding(repo, item["path"], item["sha256"], item["blob"])
        if schema == RELATIVE_PERIOD_SCHEMA:
            authenticate_relative_period_freeze(record, repo)
        if schema == ALTERNATIVE_GWIN_SCHEMA:
            authenticate_alternative_gwin_source(record, repo)
        if schema in ("STEP4_R3_S4_DISCOUNTED_COMPLETION_ROOTS_V1", S4_DISCOUNTED_TERMINAL_SCHEMA,
                       SELECTED_TERMINAL_SCHEMA):
            if schema != S4_DISCOUNTED_TERMINAL_SCHEMA:
                row, = roots
            else:
                row = roots[0]
                probes.require(all((root["source"], root["fixture"]) == (row["source"], row["fixture"])
                                   for root in roots), "discounted S4 source and fixture census differs")
            freeze = record["fixture_freeze"]

            def git(*args):
                return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])

            git("merge-base", "--is-ancestor", freeze, "HEAD")
            probes.require(
                git("diff-tree", "--no-commit-id", "--name-status", "-r", freeze).decode().splitlines()
                == ["A\t" + row["fixture"]] and not git("ls-tree", freeze, "--", row["source"])
                and git("rev-parse", freeze + ":" + row["fixture"]).decode().strip() == row["fixture_blob"],
                ("selected terminal" if schema == SELECTED_TERMINAL_SCHEMA else "discounted S4")
                + " fixture was not frozen before candidate integration")
    if schema == SELECTED_ENDPOINT_SCHEMA:
        authenticate_selected_origins(record, repo, digest, check_files=check_files)
    if schema == SELECTED_TERMINAL_SCHEMA:
        authenticate_selected_terminal_origins(record, repo, check_files=check_files)
    return path, record


def donor_registry(repo):
    raw = REGISTRY.read_bytes()
    probes.require(hashlib.sha256(raw).hexdigest() == REGISTRY_SHA256,
                   "Round 3 registry file bytes differ")
    return validated_registry(json.loads(raw), repo)


def r2_successor_registry(repo, *, check_files=True):
    raw = R2_SUCCESSOR.read_bytes()
    probes.require(hashlib.sha256(raw).hexdigest() == R2_SUCCESSOR_SHA256,
                   "Round 2 successor source binding differs")
    review = json.loads(raw)
    frozen = (R2 / "SUPPLEMENTAL_ROOTS.json").read_bytes()
    probes.require(review["schema"] == R2_SUCCESSOR_SCHEMA and review["proof_acceptance"] is False
                   and hashlib.sha256(frozen).hexdigest() == review["frozen_registry_sha256"],
                   "Round 2 frozen registry or successor disposition differs")
    record = json.loads(frozen)
    sources = review["sources"]
    probes.require(len(sources) == len({s["path"] for s in sources}) == 3
                   and {s["scope"] for s in sources} ==
                   {"s2-endpoint-generic", "universal-clearance", "window-countermodel"},
                   "Round 2 successor source population differs")
    git = ["git", "--no-replace-objects", "-C", repo]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if check_files:
        subprocess.run([*git, "merge-base", "--is-ancestor", review["predecessor"], head], check=True)
    for source in sources:
        rows = [row for row in record["roots"] if row["source"] == source["path"]]
        probes.require(rows and [row["id"] for row in rows] == source["root_ids"]
                       and all((row["scope"], row["source_blob"], row["source_sha256"]) ==
                               (source["scope"], source["preimage_git_blob"], source["preimage_sha256"])
                               for row in rows), "Round 2 successor source preimage differs")
        if check_files:
            blobs = subprocess.check_output([*git, "rev-parse", review["predecessor"] + ":" + source["path"],
                                             head + ":" + source["path"]], text=True).splitlines()
            probes.require(blobs == [source["preimage_git_blob"], source["postimage_git_blob"]],
                           "Round 2 successor source differs from committed transition: " + source["path"])
        for row in rows:
            row["source_commit"] = head
            row["source_blob"] = source["postimage_git_blob"]
            row["source_sha256"] = source["postimage_sha256"]
    R2_VALIDATE(record, repo, check_files=check_files)
    record["schema"] = R2_SUCCESSOR_SCHEMA
    return record


def registry(repo, scope):
    path = REGISTRY
    central = next((schema for schema, (_, _, _, names) in CENTRAL.items() if scope in names), None)
    if central:
        path, record = central_registry(central, repo)
    elif scope in probes.SCOPE_COUNTS:
        path, record = R2_SUCCESSOR, r2_successor_registry(repo)
    else:
        record = donor_registry(repo)
    if scope is None:
        return path, record, record["roots"]
    probes.require(scope in record["scopes"], "unknown Round 3 scope")
    rows = [row for row in record["roots"] if row["scope"] == scope]
    probes.require([row["id"] for row in rows] == record["scopes"][scope]["root_ids"],
                   "Round 3 scope routing differs")
    return path, record, rows


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def route_driver():
    import qualify
    qualify.registry = registry
    return qualify


def per_root_policy(q, graph, rows):
    """Apply the registered requirements to each authenticated root's own cone."""
    nodes = {}
    with graph.open(encoding="utf-8") as stream:
        for line in stream:
            record = json.loads(line)
            if "schema" in record:
                break
            nodes[record["name"]] = (
                record["module"], set().union(*(record[channel] for channel in q.CHANNELS)))
    results = {}
    for row in rows:
        policy = row.get("dependency_policy", {})
        forbidden = set(policy.get("forbidden_exact_additions", []))
        if policy.get("use_existing_analytic_exclusions"):
            forbidden |= q.checks.FORBIDDEN
        forbidden_origins = set(policy.get("forbidden_origins", []))
        allowed_project_modules = policy.get("allowed_project_modules")
        required = set(policy.get("required_actual_inputs", []))
        origins = policy.get("required_origins", {})
        seen, pending = set(), [row["root"]]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            origin, dependencies = nodes[current]
            probes.require(current not in forbidden and origin not in forbidden_origins,
                           f"{row['id']} reaches forbidden declaration or origin: {current} ({origin})")
            if allowed_project_modules is not None:
                probes.require(origin.split(".", 1)[0] in q.STANDARD or origin in allowed_project_modules,
                               f"{row['id']} has unregistered project origin: {current} ({origin})")
            if current in origins:
                probes.require(origin == origins[current], f"{row['id']} has wrong origin: {current}")
            seen.add(current)
            pending.extend(dependencies - seen)
        probes.require(required <= seen,
                       f"{row['id']} misses required inputs: {sorted(required - seen)}")
        results[row["id"]] = {
            "root": row["root"], "reachable": len(seen), "required_inputs": sorted(required),
            "checked_origins": origins, "forbidden_inputs": sorted(forbidden),
            "forbidden_origins": sorted(forbidden_origins),
        }
        if allowed_project_modules is not None:
            results[row["id"]]["allowed_project_modules"] = allowed_project_modules
    return results


def terminal_guard(repo, terminal):
    from types import SimpleNamespace

    direct = load("r3_selected_terminal_endpoint_checker", S3 / "direct4_qualify.py")
    _, original, _ = direct.load_tools(repo)
    module = terminal["module"]
    probes.require((module, terminal["root"]) in TERMINAL_ROOTS.values(),
                   "wrong terminal audit root or module")
    return direct, direct.endpoint_cut_source(SimpleNamespace(
        __file__=original.__file__, S3=module.removesuffix("Terminal"), TERMINAL=terminal["root"]))


def terminal_endpoint_cut(q, args, evidence, stock, terminal, *, execute):
    direct, guard_source = terminal_guard(args.repo, terminal)
    core = Path("Zeta23/OPICANativeTerminal/AuditCore.lean")
    core_source = args.repo / core
    probes.require(core_source.read_bytes()
                   == q.git(args.repo, "--no-replace-objects", "show", stock["head"] + ":" + core.as_posix())
                   == q.git(args.repo, "--no-replace-objects", "show", direct.narrow.BASE + ":" + core.as_posix()),
                   "selected terminal needs the original committed endpoint audit core")
    receipt = evidence / "selected-terminal-endpoint-cut.json"
    guard = evidence / "SelectedEndpointCut.lean"
    objects = Path("selected-terminal-audit-objects")
    core_object = objects / core.with_suffix(".olean")
    stage = Path(stock["stage"])
    retained = None if execute else json.loads(receipt.read_bytes())
    origin = evidence if execute else Path(retained["executed_evidence_path"])
    original_repo = args.repo if execute else Path(retained["executed_repo_path"])
    commands = {
        "selected-terminal-audit-core": q.lean(origin / objects, "--root=" + str(original_repo),
                                               "-o", origin / core_object, original_repo / core),
        "selected-terminal-rh-endpoint-cut": q.lean(origin / objects, "--tstack=400000", origin / guard.name),
    }
    if execute:
        probes.require(stage == args.stage, "selected terminal audit stage differs from the stock stage")
        (evidence / core_object).parent.mkdir(parents=True, exist_ok=False)
        with guard.open("xb") as stream:
            stream.write(guard_source.encode())
        runner = q.Commands(stage, evidence)
        for tag, argv in commands.items():
            runner.run(tag, argv)
    probes.require(guard.read_bytes() == guard_source.encode(), "selected terminal endpoint guard source changed")
    hashes = {tag: q.sha(evidence / (tag + ".command.json")) for tag in commands}
    for tag, argv in commands.items():
        command, log = direct.verify_command(q, evidence, tag, hashes[tag], argv)
        probes.require(command["cwd"] == str(stage), "selected terminal audit used the wrong stage")
        if tag == "selected-terminal-rh-endpoint-cut":
            probes.require(log.count("S3_RH_ENDPOINT_CUT_PASS") == 1, "selected terminal endpoint cut incomplete")
    result = {
        "schema": "PR333_R3_TERMINAL_ENDPOINT_CUT_V1", "head": stock["head"], "tree": stock["tree"],
        "root": terminal["root"], "proof_acceptance": False,
        "executed_evidence_path": str(origin), "executed_repo_path": str(original_repo),
        "audit_core_source_sha256": q.sha(core_source), "guard_source_sha256": q.sha(guard),
        "audit_core_object_sha256": q.sha(evidence / core_object), "commands": hashes,
    }
    if execute:
        q.save(receipt, result)
    else:
        probes.require(result == retained, "selected terminal endpoint cut receipt changed")
    return q.sha(receipt)


def verify_policy(q, args, evidence, *, stage=None, execute_endpoint=False):
    stock, record, rows = q.verify_closure(args.repo, args.head, args.scope, evidence, stage)
    from compact_dependency_rebuild import NAME, verify_reuse
    directory = evidence / "dependency-rebuild"
    rebuild = verify_reuse(stock["head"], stock["tree"], directory, stock["runtime"])
    probes.require(rebuild["compiler_sha256"] == stock["environment"]["compiler_file"]["sha256"]
                   and rebuild["source_pins"] == stock["environment"]["packages"],
                   "Round 3 proofs and independent dependency rebuild did not share runtime and package pins")
    graph = evidence / "closure.jsonl"
    result = {
        "schema": "PR333_R3_PER_ROOT_CLOSURE_POLICY_V1", "head": stock["head"], "tree": stock["tree"],
        "registry_sha256": stock["registry_sha256"], "router_sha256": q.sha(Path(__file__)),
        "clean_dependency_rebuild_sha256": q.sha(directory / NAME),
        "compact_dependency_reuse_sha256": q.sha(directory / "compact-dependency-reuse.json"),
        "graph_sha256": q.sha(graph), "stock_sha256": q.sha(evidence / "stock.json"),
        "closure_sha256": q.sha(evidence / "closure.json"),
        "roots": per_root_policy(q, graph, rows), "proof_acceptance": False,
    }
    if record["schema"] in {SELECTED_ENDPOINT_SCHEMA, SELECTED_TERMINAL_SCHEMA}:
        check_selected_stage_bindings(record, stock)
        result["exact_selected_origin_lock_sha256"] = SELECTED_ORIGIN_LOCK_SHA256
        result["selected_m48_origin_transition"] = M48_TRANSITION
    if record["schema"] == ALTERNATIVE_GWIN_SCHEMA:
        for path in record["allowed_project_source_paths"]:
            probes.require(stock["project_source_sha256"].get("project-sources/" + path)
                           == record["donor_source_bindings"][path]["sha256"],
                           "alternative GWIN proof used a different required origin source: " + path)
    if record["schema"] in TERMINAL_ROOTS:
        identity = TERMINAL_ROOTS[record["schema"]]
        terminal, = (row for row in rows if (row["module"], row["root"]) == identity)
        result["exact_terminal_endpoint_cut_sha256"] = terminal_endpoint_cut(
            q, args, evidence, stock, terminal, execute=execute_endpoint)
    return result


def check_selected_stage_bindings(record, stock):
    for path, source in record["selected_origin_source_bindings"].items():
        retained = "project-sources/" + path
        probes.require(stock["project_source_sha256"].get(retained) == source["sha256"],
                       "selected completion proof used a different required origin source: " + path)


def check_policy_receipt(q, args, evidence, *, stage=None):
    result = verify_policy(q, args, evidence, stage=stage)
    receipt = json.loads((evidence / "r3-per-root-closure.json").read_bytes())
    probes.require(result == receipt, "Round 3 per-root closure policy receipt changed")
    return result


def fresh_replay(q, args, evidence, *, execute=False):
    """Use the delivered fresh checker command and verifier on a supplemental scope."""
    from types import SimpleNamespace

    helper = load("r3_supplemental_fresh_checker", S3 / "kernel_qualify.py")
    policy = check_policy_receipt(q, args, evidence, stage=args.stage)
    if execute:
        stage = args.stage
    else:
        stage = Path(json.loads((evidence / "stock.json").read_bytes())["stage"])
    runtime = json.loads((evidence / "runtime-receipt.json").read_bytes())
    consumer = "R2Probe.Check" + probes.module_stem(args.scope)
    receipt_path = evidence / "r3-fresh-kernel.json"
    original_evidence = evidence if execute else Path(
        json.loads(receipt_path.read_bytes())["executed_evidence_path"])
    proof_args = SimpleNamespace(stage=stage, evidence=original_evidence, out=evidence)
    binding = {"consumer": consumer}
    command = helper.fresh_argv(proof_args, binding)
    log_path = evidence / "fresh-stock-kernel.command.json"
    toolbin = Path(runtime["installed_root"]).resolve() / "bin"
    if execute:
        with helper.execution_environment(toolbin):
            output = q.Commands(stage, evidence).run("fresh-stock-kernel", command)
            helper.check_fresh_log(output, binding)
        probes.require(check_policy_receipt(q, args, evidence, stage=stage) == policy,
                       "Round 3 staged source or object binding changed during fresh replay")
    log = helper.verify_command(q, proof_args, "fresh-stock-kernel", q.sha(log_path), command)
    helper.check_fresh_log(log, binding)
    receipt = {
        "schema": "PR333_R3_FRESH_KERNEL_V1", "head": policy["head"], "tree": policy["tree"],
        "scope": args.scope, "checker_adapter_sha256": q.sha(S3 / "kernel_qualify.py"),
        "closure_policy_sha256": q.sha(evidence / "r3-per-root-closure.json"),
        "command_sha256": q.sha(log_path), "consumer": consumer,
        "executed_evidence_path": str(original_evidence),
        "status": "PASS_FRESH_STOCK_KERNEL_REPLAY", "proof_acceptance": False,
    }
    if execute:
        q.save(receipt_path, receipt)
    else:
        probes.require(json.loads(receipt_path.read_bytes()) == receipt,
                       "Round 3 fresh kernel receipt changed")


def source_packets(args):
    path, record, _ = registry(args.repo, None)
    generated = probes.generate(record, path, args.repo, args.out, sorted(record["scopes"]))
    probes.require(generated["root_count"] == 90, "generated comparison census")


def central_packets(args):
    args.out.mkdir()
    for schema, (_, _, count, names) in CENTRAL.items():
        path, record = central_registry(schema, args.repo)
        generated = probes.generate(record, path, args.repo, args.out / names[0], list(names))
        probes.require(generated["root_count"] == count, "generated central comparison census")


def r2_successor_packets(args):
    record = r2_successor_registry(args.repo)
    generated = probes.generate(record, R2_SUCCESSOR, args.repo, args.out, sorted(record["scopes"]))
    probes.require(generated["root_count"] == 61, "generated Round 2 successor comparison census")


def activation_scopes(record, scopes, predecessor, *, schema=ACTIVATION_SCHEMA, digest=REGISTRY_SHA256):
    probes.require(type(record) is dict and set(record) == {
        "schema", "registry_sha256", "reviewed_predecessor", "scopes"},
        "unexpected Round 3 campaign activation fields")
    probes.require(record["schema"] == schema
                   and record["registry_sha256"] == digest
                   and record["reviewed_predecessor"] == predecessor,
                   "Round 3 campaign is not bound to the reviewed predecessor and registry")
    requested = record["scopes"]
    probes.require(type(requested) is list and requested and all(type(name) is str for name in requested)
                   and len(requested) == len(set(requested)) and set(requested) <= set(scopes),
                   "Round 3 campaign requires distinct exact registered scope names")
    return requested


def pull_request_plan(args, scopes):
    """Activate only a new campaign marker on the exact PR synchronization."""
    probes.require(COMMIT.fullmatch(args.head or "") and COMMIT.fullmatch(args.previous_head),
                   "invalid current or previous pull request head")
    q = route_driver()
    ident = q.identity(args.repo, args.head)
    path = ACTIVATION.relative_to(args.repo).as_posix()
    if not ACTIVATION.is_file():
        return [], None
    previous = q.git(args.repo, "rev-parse", args.previous_head + "^{commit}").decode().strip()
    probes.require(previous == args.previous_head and previous != ident["head"],
                   "campaign requires the previous and current pull request commits")
    changed = q.git(args.repo, "diff", "--name-only", "--no-renames", "-z", previous, ident["head"], "--", path)
    if not changed:
        return [], None
    probes.require(changed == path.encode() + b"\x00", "unexpected campaign marker source change")
    marker = ACTIVATION.read_bytes()
    probes.require(q.git(args.repo, "show", ident["head"] + ":" + path) == marker,
                   "campaign marker must be committed on the exact requested source")
    probes.require(q.git(args.repo, "merge-base", previous, ident["head"]).decode().strip() == previous,
                   "campaign requires a reviewed ancestor of the current pull request head")
    record = json.loads(marker)
    schema = record.get("schema") if isinstance(record, dict) else None
    if schema == R2_ACTIVATION_SCHEMA:
        r2 = r2_successor_registry(args.repo)
        selected = activation_scopes(record, r2["scopes"], previous, schema=R2_ACTIVATION_SCHEMA,
                                     digest=R2_SUCCESSOR_SHA256)
        campaign = "r2-successor"
    elif schema == MIXED_ACTIVATION_SCHEMA:
        r2_names = set(r2_successor_registry(args.repo)["scopes"])
        r3_names = set(scopes)
        probes.require(not r2_names & r3_names, "Round 2 and Round 3 scope names overlap")
        selected = activation_scopes(record, r2_names | r3_names, previous,
                                     schema=MIXED_ACTIVATION_SCHEMA, digest=MIXED_REGISTRY_DIGESTS)
        probes.require(r2_names.intersection(selected) and r3_names.intersection(selected),
                       "mixed compact campaign requires scopes from both registries")
        campaign = MIXED_CAMPAIGN
    else:
        selected = activation_scopes(record, scopes, previous)
        campaign = "r3"
    return selected, {
        "head": ident["head"], "tree": ident["tree"], "reviewed_predecessor": previous,
        "marker": path, "marker_sha256": hashlib.sha256(marker).hexdigest(),
        "campaign": campaign,
    }


def matrix_plan(args):
    _, record, _ = registry(args.repo, None)
    scopes = dict(record["scopes"])
    digests = dict.fromkeys(scopes, REGISTRY_SHA256)
    for schema, (path, digest, _, _) in CENTRAL.items():
        if path.is_file():
            _, central = central_registry(schema, args.repo)
            probes.require(not scopes.keys() & central["scopes"].keys(), "central scope overlaps donor scopes")
            scopes.update(central["scopes"])
            digests.update(dict.fromkeys(central["scopes"], digest))
    activation = None
    if args.previous_head is not None:
        probes.require(args.scope is None, "explicit scope cannot override a pull request activation")
        requested, activation = pull_request_plan(args, scopes)
    elif args.scope in probes.SCOPE_COUNTS:
        requested = [args.scope]
    elif args.scope and args.scope != "all":
        probes.require(args.scope in scopes, "unknown requested Round 3 proof scope")
        requested = [args.scope]
    else:
        requested = sorted(scopes)
    campaign = activation["campaign"] if activation else ("r3" if requested else "source-only")
    if requested and set(requested) <= probes.SCOPE_COUNTS.keys():
        campaign = "r2-successor"
    if campaign in ("r2-successor", MIXED_CAMPAIGN):
        r2_names = set(requested) & probes.SCOPE_COUNTS.keys()
        scopes.update({name: {"execution_path": "EXISTING_SUPPLEMENTAL_DRIVER"} for name in r2_names})
        digests.update(dict.fromkeys(r2_names, R2_SUCCESSOR_SHA256))
    digest = REGISTRY_SHA256
    if campaign == "r2-successor":
        digest = R2_SUCCESSOR_SHA256
    elif campaign == MIXED_CAMPAIGN:
        digest = MIXED_REGISTRY_DIGESTS
    args.out.write_bytes((json.dumps({
        "registry_sha256": digest,
        "registry_sha256_by_scope": {name: digests[name] for name in requested},
        "scopes": requested,
        "activation": activation,
        "campaign": campaign,
        "execution_routes": {name: scopes[name]["execution_path"] for name in requested},
        "proof_acceptance": False,
    }, indent=2, sort_keys=True) + "\n").encode())


def run_phase(args):
    _, record, _ = registry(args.repo, args.scope)
    route = record["scopes"][args.scope].get("execution_path", "EXISTING_SUPPLEMENTAL_DRIVER")
    probes.require(route == "EXISTING_SUPPLEMENTAL_DRIVER",
                   "the seven S3 roots require the delivered actual7 and kernel qualifier")
    q = route_driver()
    if args.phase == "compare":
        probes.require(args.first and args.second and args.first != args.second,
                       "two distinct existing evidence directories are required")
        for evidence in (args.first, args.second):
            fresh_replay(q, args, evidence)
        args.require_alternate = True
        q.compare(args)
        from compact_dependency_rebuild import NAME
        comparison = json.loads(args.out.read_bytes())
        builds = [q.sha(evidence / "dependency-rebuild" / NAME) for evidence in (args.first, args.second)]
        probes.require(builds[0] == builds[1], "Round 3 repeats use different clean compact preparations")
        q.save(args.out.with_name("r3-dependency-repeat.json"), {
            "schema": "PR333_R3_COMPACT_CLEAN_DEPENDENCY_REPEAT_V1",
            "head": comparison["head"], "tree": comparison["tree"], "scope": args.scope,
            "both_repeats_reuse_authenticated_clean_compact_preparation": True,
            "clean_rebuild_sha256": builds[0],
            "supplemental_repeat_sha256": q.sha(args.out), "proof_acceptance": False,
        })
    elif args.phase == "stock":
        probes.require(args.stage and args.source_receipt and args.runtime_receipt and args.repeat,
                       "stock inputs missing")
        q.stock(args)
    elif args.phase == "closure":
        probes.require(args.stage is not None, "closure stage required")
        q.closure(args)
        q.save(args.out / "r3-per-root-closure.json", verify_policy(
            q, args, args.out, stage=args.stage, execute_endpoint=True))
    elif args.phase == "fresh":
        probes.require(args.stage is not None, "fresh kernel stage required")
        fresh_replay(q, args, args.out, execute=True)
    else:
        probes.require(args.stage is not None, "alternate stage required")
        fresh_replay(q, args, args.out)
        q.alternate(args)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("generate", "generate-central", "generate-r2-successor", "matrix", "stock", "closure", "fresh", "alternate", "compare"))
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--head")
    parser.add_argument("--scope")
    parser.add_argument("--previous-head")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source-receipt", type=Path)
    parser.add_argument("--runtime-receipt", type=Path)
    parser.add_argument("--repeat", choices=("a", "b"))
    parser.add_argument("--first", type=Path)
    parser.add_argument("--second", type=Path)
    args = parser.parse_args(argv)
    for key in ("repo", "stage", "out", "source_receipt", "runtime_receipt", "first", "second"):
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    probes.require(args.repo == REPO, "run from the authenticated source checkout")
    if args.phase == "matrix":
        matrix_plan(args)
    elif args.phase in ("generate", "generate-central", "generate-r2-successor"):
        original = probes.validate_registry
        probes.validate_registry = validated_registry
        try:
            generators = {"generate": source_packets, "generate-central": central_packets,
                          "generate-r2-successor": r2_successor_packets}
            generators[args.phase](args)
        finally:
            probes.validate_registry = original
    else:
        probes.require(args.head and args.scope, "--head and --scope required")
        original = probes.validate_registry
        probes.validate_registry = validated_registry
        try:
            run_phase(args)
        finally:
            probes.validate_registry = original


if __name__ == "__main__":
    main()
