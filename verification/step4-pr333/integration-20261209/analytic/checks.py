"""Fail-closed parsing and four-channel auditing for supplemental analytic roots.

This module deliberately has no compiler or Git side effects when imported.
The existing frozen contracts and expectation files are not changed.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1]
sys.path.insert(0, str(VERIFY))
from closure_successor import AXIOMS, CHANNELS, KINDS, STANDARD
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require

TYPE_MARKER = "STEP4_ANALYTIC_EXACT_TYPE_PASS"
BINDER_MARKER = "STEP4_ANALYTIC_BINDERS_PASS"
BINDER_FAILURE = "ANALYTIC binder signature mismatch"
TYPE_FAILURE = "M27 exact elaborated type mismatch"

BINDER_HELPER = '''
namespace Step4AnalyticVerifier
open Lean
private partial def binderSignature (type : Expr) : MetaM (List BinderInfo) := do
  let type ← Meta.whnf type
  match type with
  | .forallE name domain body binder =>
    Meta.withLocalDecl name binder domain fun x => do
      return binder :: (← binderSignature (body.instantiate1 x))
  | _ => return []
end Step4AnalyticVerifier
'''


def sha256(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def exact_probe(root, expected):
    rigid = challenge(root, expected)
    marker = f'  Lean.logInfo "{MARKER}"'
    require(rigid.count(marker) == 1, "unexpected inherited comparison template")
    # One elaboration command: an exact-type error must not be followed by a
    # separate successful binder command. Definitional equality alone ignores
    # explicit versus implicit binders, so the second check is still necessary.
    return rigid.replace(marker, f'''  Lean.logInfo "{TYPE_MARKER} {root}"
  unless (← Step4AnalyticVerifier.binderSignature actual) ==
      (← Step4AnalyticVerifier.binderSignature wanted) do
    throwError "{BINDER_FAILURE}"
  Lean.logInfo "{BINDER_MARKER} {root}"''')


def check_stock_log(log, roots):
    """Require the exact named multiset, not a count of anonymous pass strings."""
    require(len(roots) == len(set(roots)) and bool(roots), "empty or duplicate requested roots")
    for marker in (TYPE_MARKER, BINDER_MARKER):
        reports = re.findall(re.escape(marker) + r" ([A-Za-z_][A-Za-z0-9_'.]*)", log)
        require(Counter(reports) == Counter(roots), f"missing, repeated or unexpected {marker} report")
    reports = re.findall(r"(?m)^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log)
    require(Counter(reports) == Counter(roots), "axiom report root population differs")
    axioms = {root: parse_axiom_report(root, log) for root in roots}
    require(all(a is not None and set(a) <= AXIOMS for a in axioms.values()), "invalid axiom report")
    return axioms


def check_negative(returncode, log, diagnostic=TYPE_FAILURE):
    require(returncode != 0, "negative control was accepted")
    require(diagnostic in log, "negative failed before its intended checker")
    require(not any(s in log for s in ("unknown module prefix", "does not exist", "invalid object file")),
            "missing dependency cannot qualify a negative control")
    if diagnostic == TYPE_FAILURE:
        require(TYPE_MARKER not in log and BINDER_MARKER not in log, "negative emitted a pass")
    elif diagnostic == BINDER_FAILURE:
        require(TYPE_MARKER in log and BINDER_MARKER not in log, "binder control did not reach strict check")


# These are old closing routes, not permitted new analytic suppliers. Actual
# arithmetic definitions and conditional receivers remain available by scope.
FORBIDDEN = {
    "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "IsPolar.exists_window_sub_mul_le",
    "Data.short_forms", "Data.enough_forms", "Data.integral_forms_long",
    "Data.exists_indexDvd_Bmu_divisible", "Data.hybrid_short_index",
    "star_inequality", "eventually_primeError_le_rpow",
    "Zeta23.Step4Compression.Weighted.S2.selected_prime_historical_calibration",
    "Zeta23Arithmetic.Principal.principal_weighted_upper",
}
PROJECTS = {"Zeta23", "Zeta23Arithmetic", "Zeta23WindowArithmetic"}
EXTERNALS = {"OAI", "PrimeNumberTheoremAnd", "RellichKondrachov"}


GWIN = "Zeta23.Step4Compression.Analytic.GWIN."
REQUIRED_DEPENDENCIES = {
    GWIN + "common_polar_moment_radius": {"IsPolar.eventually_moment_le"},
    GWIN + "exists_window_sub_mul_le_gamma": {
        "IsPolar.eventually_moment_le", GWIN + "common_polar_moment_radius", GWIN + "gamma_signed_mean_uniform"},
    GWIN + "gamma_second_scale_rebase_receiver": {
        GWIN + "exists_window_sub_mul_le_gamma",
        "Zeta23Arithmetic.Research.Step4Compression.S34Slack.relaxed_upper_of_selector"},
}


def audit_graph(graph, roots, *, external=False):
    """Resolve every edge and origin and reject extras, forbidden routes/axioms.

    ``roots`` is a sequence of (declaration, actual originating module) pairs.
    The fourth channel is checked as an explicit subset of expression/structural
    dependencies, matching the independently compiled Step4Closure exporter.
    """
    require(roots and len({r for r, _ in roots}) == len(roots), "duplicate or empty closure roots")
    allowed = STANDARD | PROJECTS | (EXTERNALS | {"Family003Selector"} if external else set())
    nodes, edges = {}, dict.fromkeys(CHANNELS, 0)
    with Path(graph).open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            if "schema" in row:
                require(row == {"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                                "roots": [list(pair) for pair in roots]}, "closure footer/root mismatch")
                require(not stream.read(1), "records after closure footer")
                break
            require(set(row) == {"name", "module", "kind", *CHANNELS}, "unexpected closure fields")
            name, origin, kind = row["name"], row["module"], row["kind"]
            require(isinstance(name, str) and name and name not in nodes, "duplicate or empty declaration")
            require(isinstance(origin, str) and origin.split(".", 1)[0] in allowed,
                    f"unregistered origin: {origin}")
            require(not origin.startswith("Zeta23.RHReference."), "archived endpoint origin")
            require(kind in KINDS and (kind != "AXIOM" or name in AXIOMS), f"unapproved axiom/kind: {name}")
            require(name not in FORBIDDEN, f"forbidden dependency: {name}")
            for channel in CHANNELS:
                refs = row[channel]
                require(isinstance(refs, list) and all(isinstance(n, str) and n for n in refs)
                        and refs == sorted(set(refs)), f"invalid dependency list: {name}/{channel}")
                edges[channel] += len(refs)
            deps = set().union(*(row[c] for c in CHANNELS[:3]))
            require(set(row["instance_refs"]) <= deps, "unaccounted instance dependency")
            nodes[name] = (origin, kind, deps)
        else:
            raise ValueError("missing closure footer")
    union, counts = set(), {}
    for root, expected_module in roots:
        require(root in nodes and nodes[root][:2] == (expected_module, "THEOREM"), "wrong root origin/kind")
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            require(name in nodes, f"unresolved dependency: {name}")
            reached.add(name)
            pending.extend(nodes[name][2] - reached)
        required = REQUIRED_DEPENDENCIES.get(root, set())
        require(required <= reached, f"required proof inputs missing for {root}: {sorted(required - reached)}")
        union.update(reached)
        counts[root] = len(reached)
    require(len(union) == len(nodes), "unrequested closure declarations")
    return {"roots": counts, "declarations": len(nodes), "edges": edges,
            "sha256": sha256(graph), "forbidden": sorted(FORBIDDEN),
            "source_origin_modules": sorted({v[0] for v in nodes.values()}),
            "required_dependencies": {r: sorted(REQUIRED_DEPENDENCIES.get(r, set())) for r, _ in roots}}
