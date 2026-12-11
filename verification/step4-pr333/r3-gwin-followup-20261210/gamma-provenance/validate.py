#!/usr/bin/env python3
"""Authenticate a source-only successor proposal; never qualify a proof.

This program does not import, patch, or call the central qualifier. Its output
preserves the original scope and records exact, separately authenticated fixture
transitions for possible future adoption. All rejection guards survive python -O.
"""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MANIFEST_SHA256 = "f0518f32def98969d54bee59ecf664512f06164165e82fc6ff119bb216743424"
COUNTS = {"s1": 25, "s2": 10, "gwin": 4, "family003-receiver": 1,
          "family003": 6, "s1-original": 8, "s2-original": 2, "gwin-original": 7}
VERIFY = "verification/step4-pr333/"

# The full-history view of the actual composition retains these merge seals
# for named paths that are byte-identical to their exact first parents. No
# fixture repair is added to the original freeze-to-base history.
R2_BINDING_SEAL = "832323de1f765f7a8f703ef5ff3e74a9a7a162e9"
PUBLICATION_SEAL = "3dc7023b9ba36c191204914470ff7b6e2a8484ba"
ROUND3_DONOR_SEAL = "fcb5e2c969438028371679b9f441eeba872383f3"
INTEGRATION_SEALS = {
    R2_BINDING_SEAL: ("c2da0d5d0e81178f605d14a6c48650e41af0ddff",
                     "9f62bf89b4e86adcdfea155c2322859bed000bdd", 2),
    PUBLICATION_SEAL: ("c202f2b899d2bdff8096aa8169a6f816583a35b8", R2_BINDING_SEAL, 2),
    ROUND3_DONOR_SEAL: ("73903c6d38c0bdeadc2e69a5542a7f80a1a3a77e", PUBLICATION_SEAL, 17),
}


class ProvenanceError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ProvenanceError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_oid(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def identity(data):
    return {"git_blob": git_oid("blob", data), "sha256": sha256(data), "size": len(data)}


def check_identity(data, expected, label):
    require(identity(data) == expected, label + ": blob/SHA-256/size differs")


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def relative_path(path):
    require(isinstance(path, str) and path and "\\" not in path, "invalid relative path")
    p = PurePosixPath(path)
    require(not p.is_absolute() and p.as_posix() == path and
            all(x not in ("", ".", "..") for x in p.parts), "unsafe relative path: " + path)
    return p


def read_regular(root, relative):
    p = Path(root).resolve()
    for part in relative_path(relative).parts:
        p = p / part
        require(not p.is_symlink(), "symlink not permitted: " + str(p))
    require(p.is_file(), "required regular file missing: " + str(p))
    return p.read_bytes()


def load_manifest(proposal_root=HERE):
    data = read_regular(proposal_root, "manifest.json")
    require(sha256(data) == MANIFEST_SHA256, "manifest is not the approved exact proposal")
    m = json.loads(data)
    require(m["schema"] == "R3_GWIN_FIXTURE_SUCCESSOR_PROPOSAL_MANIFEST_V1" and
            m["status"] == "PROPOSED_NOT_ADOPTED" and m["target_scope"] == "gwin-original",
            "proposal manifest schema/scope")
    return m


class GitReader:
    """Only read Git objects/history. Missing objects never trigger a fetch.

    The optional history repository supplies missing objects by object identity;
    it cannot override HEAD in the source repository. Raw objects are rehashed.
    """

    def __init__(self, source_repo, history_repo=None):
        self.source = Path(source_repo).resolve()
        self.repos = [self.source]
        if history_repo is not None and Path(history_repo).resolve() != self.source:
            self.repos.append(Path(history_repo).resolve())
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
                        GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
        version = self.run(self.source, ["--version"])
        match = re.match(rb"git version ([0-9]+)\.([0-9]+)", version.stdout)
        require(version.returncode == 0 and match is not None and
                tuple(map(int, match.groups())) >= (2, 56),
                "Git 2.56 or later required for the reviewed no-lazy-fetch environment")
        self.cache = {}
        self.object_sources = {}
        for repo in self.repos:
            p = self.run(repo, ["rev-parse", "--is-shallow-repository"])
            require(p.returncode == 0 and p.stdout.strip() == b"false", "complete Git graph required")
            p = self.run(repo, ["rev-parse", "--git-path", "info/grafts"])
            require(p.returncode == 0, "cannot inspect Git graph configuration")
            grafts = Path(p.stdout.decode().strip())
            if not grafts.is_absolute():
                grafts = repo / grafts
            require(not grafts.exists() or grafts.stat().st_size == 0, "Git grafts are not permitted")

    def run(self, repo, args):
        return subprocess.run(["git", "--no-replace-objects", "-c", "core.fsmonitor=false",
                               "-C", str(repo), *args], env=self.env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)

    def read(self, args, *, source_only=False):
        failures = []
        for repo in self.repos[:1] if source_only else self.repos:
            p = self.run(repo, args)
            if p.returncode == 0:
                return p.stdout
            failures.append(str(repo) + ": " + p.stderr.decode(errors="replace").strip())
        raise ProvenanceError("Git read failed without fetching: " + "; ".join(failures))

    def head(self):
        oid = self.read(["rev-parse", "--verify", "HEAD"], source_only=True).decode().strip()
        require(re.fullmatch(r"[0-9a-f]{40}", oid), "unexpected source HEAD object format")
        return oid

    def raw(self, kind, oid):
        require(kind in ("commit", "tree", "blob") and re.fullmatch(r"[0-9a-f]{40}", oid),
                "invalid Git object request")
        key = (kind, oid)
        if key not in self.cache:
            failures = []
            for repo in self.repos:
                p = self.run(repo, ["cat-file", kind, oid])
                if p.returncode == 0:
                    require(git_oid(kind, p.stdout) == oid, "Git object identity differs: " + oid)
                    self.cache[key] = p.stdout
                    self.object_sources[oid] = str(repo)
                    break
                failures.append(p.stderr.decode(errors="replace").strip())
            else:
                raise ProvenanceError("missing authenticated Git object " + oid + ": " + "; ".join(failures))
        return self.cache[key]

    def commit(self, oid, expected=None):
        raw = self.raw("commit", oid)
        headers = raw.split(b"\n\n", 1)[0].splitlines()
        trees = [x[5:].decode() for x in headers if x.startswith(b"tree ")]
        parents = [x[7:].decode() for x in headers if x.startswith(b"parent ")]
        require(len(trees) == 1, "commit tree population")
        tree = self.raw("tree", trees[0])
        actual = {"tree": trees[0], "parents": parents, "commit_sha256": sha256(raw),
                  "tree_sha256": sha256(tree)}
        if expected is not None:
            require(actual == expected, "commit/tree/parent metadata differs: " + oid)
        return actual

    def file(self, commit, path):
        """Resolve each tree component from the rehashed committed root tree."""
        parts = relative_path(path).parts
        tree = self.commit(commit)["tree"]
        for index, name in enumerate(parts):
            raw, entries, offset = self.raw("tree", tree), {}, 0
            while offset < len(raw):
                space = raw.index(b" ", offset)
                end = raw.index(b"\0", space)
                mode = raw[offset:space]
                entry_name = raw[space + 1:end]
                oid = raw[end + 1:end + 21].hex()
                require(len(oid) == 40 and entry_name not in entries, "malformed Git tree")
                entries[entry_name] = (mode, oid)
                offset = end + 21
            require(name.encode() in entries, "path missing from committed tree: " + path)
            mode, oid = entries[name.encode()]
            if index == len(parts) - 1:
                require(mode in (b"100644", b"100755"), "committed path is not a regular file: " + path)
                return self.raw("blob", oid)
            require(mode == b"40000", "committed parent is not a tree: " + path)
            tree = oid
        raise ProvenanceError("empty committed file path")

    def ancestor(self, ancestor, descendant):
        self.raw("commit", ancestor)
        self.raw("commit", descendant)
        for repo in self.repos:
            p = self.run(repo, ["merge-base", "--is-ancestor", ancestor, descendant])
            if p.returncode == 0:
                return
            if p.returncode == 1:
                raise ProvenanceError("ancestry false: " + ancestor + " -> " + descendant)
        raise ProvenanceError("ancestry unavailable without fetching")

    def path_history(self, start, end, path):
        relative_path(path)
        # Simplify only inherited, tree-identical merges. Content-changing
        # commits (including changes later reverted) remain in the full history.
        return self.read(["log", "--full-history", "--simplify-merges", "--reverse",
                          "--format=%H", start + ".." + end, "--", path]).decode().splitlines()


def require_history(actual, approved, label):
    require(actual == approved, "extra/unapproved or reordered repair history: " + label)


def reviewed_source_history(git, start, head, path, expected, *, fixture=False):
    observed = git.path_history(start, head, path)
    if not observed:
        return []
    reviewed = ([R2_BINDING_SEAL, PUBLICATION_SEAL] if fixture
                else [PUBLICATION_SEAL, ROUND3_DONOR_SEAL])
    require_history(observed, reviewed, path)
    git.ancestor(ROUND3_DONOR_SEAL, head)
    for oid in observed:
        tree, inherited_parent, parent_count = INTEGRATION_SEALS[oid]
        commit = git.commit(oid)
        require(commit["tree"] == tree and len(commit["parents"]) == parent_count
                and commit["parents"][0] == inherited_parent,
                "integration seal identity differs: " + oid)
        before = git.file(inherited_parent, path)
        check_identity(before, expected, "integration first-parent preimage " + path)
        require(git.file(oid, path) == before, "integration merge changed protected bytes: " + path)
    return observed


def apply_exact(data, operations, approved_operations_sha256):
    require(sha256(canonical(operations)) == approved_operations_sha256,
            "unknown or reordered repair operations")
    for op in operations:
        require(set(op) == {"kind", "before", "after", "count"} and op["kind"] == "replace_exact",
                "unknown repair operation")
        require(type(op["count"]) is int and op["count"] > 0 and
                isinstance(op["before"], str) and isinstance(op["after"], str) and
                op["before"] and op["before"] != op["after"], "invalid exact repair operation")
        old, new = op["before"].encode(), op["after"].encode()
        require(data.count(old) == op["count"], "repair preimage occurrence count differs")
        data = data.replace(old, new)
    return data


def transition(git, path, step, previous, proposal_root):
    check_identity(previous, step["preimage"], "repair preimage")
    meta = git.commit(step["published_commit"])
    require(meta["parents"] == [step["published_parent"]], "published repair parent differs")
    before = git.file(step["published_parent"], path)
    require(before == previous, "published parent is not the exact repair preimage")
    after = apply_exact(previous, step["operations"], step["operations_sha256"])
    check_identity(after, step["postimage"], "repair postimage")
    require(git.file(step["published_commit"], path) == after, "published repair bytes differ")
    require(read_regular(proposal_root, step["published_snapshot"]) == after,
            "published snapshot differs")
    git.ancestor(step["published_parent"], step["published_commit"])
    return after


def scope_structure(registry, candidates, contracts, manifest):
    """The unchanged central scope's population, epoch and original route rules.

    These rules are reproduced explicitly for a proposal, without importing or
    rewriting scope(). The central freeze-equality predicate is recorded below
    as unsatisfied for four files, rather than replaced in that function.
    """
    require(registry["schema"] == "STEP4_ANALYTIC_SUPPLEMENTAL_SCOPES_V1", "scope schema")
    require(registry["original_contract_units"] == 186 and registry["supplier_promotions"] == 0,
            "scope authority changed")
    require(registry["compiler"] == manifest["compiler"] and registry["mathlib"] == manifest["mathlib"],
            "scope epoch")
    require(set(registry["scopes"]) == set(COUNTS), "scope population")
    s = registry["scopes"]["gwin-original"]
    require(len(s["roots"]) == len({r["root"] for r in s["roots"]}) == 7, "root population")
    require(len(s["fixtures"]) == len({f["module"] for f in s["fixtures"]}) == 5, "fixture population")
    registered = {r["unit_id"]: r for r in candidates["units"]}
    # Preserve the central last-row registry lookup. The pinned historical
    # registry contains duplicate IDs outside this seven-root scope.
    require(len(contracts["units"]) == 186, "contract denominator")
    mandatory = {r["unit_id"] for r in contracts["units"] if r.get("support_release_required")
                 and r["owner"] == "gwin" and registered[r["unit_id"]]["epoch"] == "compact"}
    require({r["registry_unit_id"] for r in s["roots"]} == mandatory, "mandatory original scope differs")
    for row in s["roots"]:
        r = registered[row["registry_unit_id"]]
        module_file = row["module"].replace(".", "/") + ".lean"
        require(r["epoch"] == "compact" and (r["root"], r["expected"], r["file"]) ==
                (row["root"], row["expected"], module_file), "frozen candidate mapping drift")
    require({r["module"].replace(".", "/") + ".lean" for r in s["roots"]} ==
            {r["path"] for r in manifest["candidate_sources"]}, "candidate source population")
    require([f["path"] for f in s["fixtures"]] == [f["path"] for f in manifest["fixtures"]],
            "fixture order/population differs")
    for f, proposed in zip(s["fixtures"], manifest["fixtures"]):
        require((f["freeze"], f["module"], f["sha256"]) ==
                (proposed["original_freeze"], proposed["module"], proposed["current"]["sha256"]),
                "original freeze or reviewed current fixture binding changed")
    return copy.deepcopy(s)


def validate(source_repo, fixture_root, *, history_repo=None, proposal_root=HERE):
    """Factory for an unadopted proposal record; no supplied authority flags."""
    m = load_manifest(proposal_root)
    git = GitReader(source_repo, history_repo)
    head = git.head()
    base, snapshot = m["baseline_commit"], m["source_snapshot_commit"]
    head_identity = git.commit(head)
    for oid, metadata in m["commits"].items():
        git.commit(oid, metadata)
    git.ancestor(base, snapshot)
    git.ancestor(snapshot, head)
    live, contents, materialized, composition_history = {}, {}, [], {}

    def live_file(path, expected):
        data = read_regular(fixture_root, path)
        check_identity(data, expected, "live fixture-root source " + path)
        live[path] = expected
        source_path = Path(source_repo) / relative_path(path)
        if source_path.exists() or source_path.is_symlink():
            check_identity(read_regular(source_repo, path), expected, "materialized source " + path)
            materialized.append(path)
        return data

    protected = m["policy_inputs"] + m["candidate_sources"]
    require(len({x["path"] for x in protected}) == len(protected) == 13, "protected input population")
    for row in protected:
        path = row["path"]
        check_identity(git.file(base, path), row["baseline"], "baseline policy/source " + path)
        check_identity(git.file(snapshot, path), row["source_snapshot"], "successor policy/source " + path)
        require(row["baseline"] == row["source_snapshot"], "central policy/candidate was changed")
        check_identity(git.file(head, path), row["source_snapshot"], "current committed policy/source " + path)
        contents[path] = live_file(path, row["source_snapshot"])
        composition_history[path] = reviewed_source_history(
            git, snapshot, head, path, row["source_snapshot"])
    s = scope_structure(json.loads(contents[m["scope_registry_path"]]),
                        json.loads(contents[VERIFY + "CANDIDATES.json"]),
                        json.loads(contents[VERIFY + "CONTRACTS.json"]), m)
    transitions, mismatch_paths = 0, []
    for f in m["fixtures"]:
        path, freeze = f["path"], f["original_freeze"]
        original = git.file(freeze, path)
        check_identity(original, f["original"], "original freeze " + path)
        require(read_regular(proposal_root, f["original_snapshot"]) == original, "original snapshot differs")
        git.ancestor(freeze, base)
        previous, previous_commit = original, freeze
        require([r["published_commit"] for r in f["repairs"]] == f["expected_path_history"],
                "repair chain order differs")
        require_history(git.path_history(freeze, base, path), f["expected_path_history"], path)
        composition_history[path] = reviewed_source_history(
            git, base, head, path, f["current"], fixture=True)
        for step in f["repairs"]:
            git.ancestor(previous_commit, step["published_commit"])
            git.ancestor(step["published_commit"], base)
            previous = transition(git, path, step, previous, proposal_root)
            previous_commit = step["published_commit"]
            transitions += 1
        check_identity(previous, f["current"], "final repair result " + path)
        for revision in (base, snapshot, head):
            require(git.file(revision, path) == previous, "current pinned fixture differs: " + path)
        require(live_file(path, f["current"]) == previous, "live fixture postimage differs")
        if original != previous:
            mismatch_paths.append(path)
    require(len(m["fixtures"]) == m["fixture_count"] == 5 and
            len(mismatch_paths) == m["repaired_fixture_count"] == 4 and
            transitions == m["repair_transition_count"] == 5, "repair population")
    require(git.head() == head, "source HEAD changed during validation")
    require(load_manifest(proposal_root) == m, "proposal changed during validation")
    for path, expected in live.items():
        check_identity(read_regular(fixture_root, path), expected, "live input changed during validation")
        if path in materialized:
            check_identity(read_regular(source_repo, path), expected, "source changed during validation")
    for f in m["fixtures"]:
        check_identity(read_regular(proposal_root, f["original_snapshot"]), f["original"],
                       "original snapshot changed during validation")
        for r in f["repairs"]:
            check_identity(read_regular(proposal_root, r["published_snapshot"]), r["postimage"],
                           "published snapshot changed during validation")
    return {
        "schema": "R3_GWIN_PROPOSED_AUTHENTICATED_SUCCESSOR_SCOPE_V1",
        "status": "PROPOSAL_SOURCE_VALIDATED",
        "manifest_sha256": MANIFEST_SHA256,
        "validator_sha256": sha256(Path(__file__).read_bytes()),
        "source": {"repository": m["repository"], "path": str(git.source), "head": head,
                   "tree": head_identity["tree"], "baseline": base, "snapshot": snapshot},
        "fixture_root": str(Path(fixture_root).resolve()),
        "history_repository": str(Path(history_repo).resolve()) if history_repo else None,
        "scope_name": "gwin-original", "scope_snapshot": s,
        "policy_inputs": copy.deepcopy(m["policy_inputs"]),
        "candidate_sources": copy.deepcopy(m["candidate_sources"]),
        "successor_provenance": copy.deepcopy(m["fixtures"]),
        "validated_integration_merge_history": composition_history,
        "authenticated_commits": copy.deepcopy(m["commits"]),
        "source_materialized_inputs": sorted(materialized),
        "object_counts_by_repository": {str(repo): sum(v == str(repo) for v in git.object_sources.values())
                                        for repo in git.repos},
        "central_freeze_equality": {"satisfied": False, "mismatch_paths": mismatch_paths,
                                    "unchanged_fixture_count": 1,
                                    "expected_existing_guard": "ValueError: fixture freeze differs"},
        "central_adoption_required": True,
        "central_qualifier_modified": False, "central_guard_bypassed": False,
        "original_freezes_preserved": True, "supplier_promotions": 0,
        "proof_acceptance": False, "canonical_admission": False,
        "independent_supplier_admitted": False,
        "stock_lean": "NOT_RUN", "closure": "NOT_RUN", "alternate_kernel": "NOT_RUN",
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo", type=Path, required=True)
    parser.add_argument("--fixture-root", type=Path, required=True,
                        help="explicit read-only current fixture/policy source tree")
    parser.add_argument("--history-repo", type=Path,
                        help="optional read-only Git object fallback; never fetched or changed")
    parser.add_argument("--output", type=Path, required=True, help="new proposal JSON, outside source trees")
    args = parser.parse_args(argv)
    try:
        output = args.output.resolve()
        for root in (HERE, args.source_repo, args.fixture_root, args.history_repo):
            if root is not None:
                require(not output.is_relative_to(Path(root).resolve()), "output must be outside read-only source roots")
        require(not output.exists() and not args.output.is_symlink(), "refusing to overwrite proposal output")
        record = validate(args.source_repo, args.fixture_root, history_repo=args.history_repo)
        with args.output.open("xb") as stream:
            stream.write(json.dumps(record, sort_keys=True, indent=2, ensure_ascii=False).encode() + b"\n")
        print("PROPOSAL_SOURCE_VALIDATED: 7 original routes; 5 fixtures; 4 repaired; 5 exact transitions")
        print("Central freeze predicate remains unsatisfied; no Lean/kernel qualification or admission.")
        return 0
    except (ProvenanceError, OSError, KeyError, TypeError, json.JSONDecodeError,
            subprocess.TimeoutExpired) as exc:
        print("PROPOSAL_REJECTED: " + str(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
