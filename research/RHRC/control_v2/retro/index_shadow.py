"""Diagnostic index for exhaustive archaeology. Never supplies admission data.

Run from research/RHRC with python -m control_v2.retro.index_shadow. The
index and blob cache live for one invocation. Compare every hit to Git's
original per-term search before retaining any timing. The production router,
including archive search and receipt generation, is deliberately untouched.
"""
from __future__ import annotations

from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import subprocess
from time import monotonic

from .git_history import GitHit, commit_time, search_git_history
from .search import DEFAULT_GIT_SEARCH_PATHS


def compare(repo: Path, anchor: str, concepts: dict[str, tuple[str, ...]],
            paths=DEFAULT_GIT_SEARCH_PATHS):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=repo, text=True)

    def refs():
        return (git("rev-parse", "HEAD", anchor), git("show-ref"))

    if not paths or git("rev-parse", "--is-shallow-repository").strip() != "false":
        raise ValueError("full history and explicit search paths required")
    before = refs()
    start = monotonic()
    terms = {term: term.lower() for group in concepts.values() for term in group}
    candidates = {term: dict.fromkeys([anchor]) for term in terms}
    # One shared changed-line stream. Literal matching here is experimental.
    # Exact per-term Git search below rejects regex, encoding or rename drift.
    cmd = ["git", "log", "--all", "--before=" + commit_time(repo, anchor),
           "--format=commit:%H", "--no-color", "--no-ext-diff", "-U0", "--", *paths]
    with subprocess.Popen(cmd, cwd=repo, stdout=subprocess.PIPE, text=True,
                          errors="replace") as proc:
        body = False
        for line in proc.stdout:
            if line.startswith("commit:"):
                sha = line[7:].strip()
                body = False
            elif line.startswith("diff --git "):
                body = False
            elif line.startswith("@@ "):
                body = True
            elif body and line.startswith(("+", "-")):
                lowered = line[1:].lower()
                for term, needle in terms.items():
                    if needle in lowered:
                        candidates[term][sha] = None
        if proc.wait():
            raise subprocess.CalledProcessError(proc.returncode, cmd)

    @lru_cache(maxsize=32)
    def files(sha):
        rows = git("ls-tree", "-r", "-z", sha, "--", *paths).split("\0")
        for_row = []
        for row in rows:
            if row:
                info, name = row.split("\t", 1)
                _, kind, oid = info.split()
                if kind == "blob":
                    for_row.append((name, oid))
        return for_row

    @lru_cache(maxsize=8192)
    def matches(oid):
        found = defaultdict(list)
        raw = subprocess.check_output(["git", "cat-file", "blob", oid], cwd=repo)
        if b"\0" not in raw[:8000]:
            for n, line in enumerate(raw.decode(errors="replace").split("\n"), 1):
                lowered = line.lower()
                for term, needle in terms.items():
                    if needle in lowered:
                        found[term].append((n, line))
        return found

    def indexed(group):
        seen = {}
        for term in group:
            for sha in candidates[term]:
                for path, oid in files(sha):
                    for number, line in matches(oid).get(term, ()):
                        seen.setdefault((sha, path, number, line),
                                        GitHit(sha, path, number, line.strip(), term))
        return tuple(sorted(seen.values(), key=lambda h: (h.commit, h.path, h.line_number, h.term)))

    indexed_seconds = monotonic() - start
    cold_seconds = 0.0
    counts = {}
    for name, group in concepts.items():
        start = monotonic()
        observed = indexed(group)
        indexed_seconds += monotonic() - start
        start = monotonic()
        baseline = search_git_history(repo, group, as_of_ref=anchor, paths=paths,
                                      all_refs_before_anchor=True)
        cold_seconds += monotonic() - start
        if observed != baseline:
            raise ValueError(f"{name}: indexed hit or first-alias order differs from cold history")
        counts[name] = len(baseline)
    if refs() != before:
        raise ValueError("ref tips changed during comparison")
    return {"diagnostic_only": True, "hits": counts, "indexed_seconds": indexed_seconds,
            "cold_seconds": cold_seconds, "blob_reuses": matches.cache_info().hits}


if __name__ == "__main__":
    from .aliases import expanded_terms, load_alias_map
    from ..router import load_actions
    from ..run_control import load_research_state

    aliases = load_alias_map(Path(__file__).with_name("CONCEPT_ALIAS_MAP.json"))
    groups = {a.concept_id: expanded_terms(a.concept_id, aliases)
              for a in load_actions() if a.retro_search_required}
    print(json.dumps(compare(Path(__file__).resolve().parents[4],
                             load_research_state().anchor.merge_commit, groups)))
