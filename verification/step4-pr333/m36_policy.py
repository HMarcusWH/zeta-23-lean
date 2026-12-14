"""M36 source scope and axiom-report policy. No proof promotion."""
import re
PARENT = "6ff8b966d0d70eafafb96b50bb2279916cace267"
PATCH = "d8d25f8df12c8abf25788bde59c1f5fe742b87ef"
PATCH_TREE = "17caa7a368005229cb6ce197c7a083c73273086f"
PREFIX = "verification/step4-pr333/"
REPAIRS = frozenset(["Zeta23/Step4Compression/Native/SignedPair/ActualInclusionExclusion.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M23RankBudget.lean","Zeta23Arithmetic/Research/Step4Compression/S3/BlockSpectrum.lean","Zeta23Arithmetic/Research/Step4Compression/S3/GreedySelection.lean","Zeta23Arithmetic/Research/Step4Compression/S3/IsotypicSpectrum.lean","Zeta23Arithmetic/Research/Step4Compression/S3/ProjectionGeometry.lean","Zeta23Arithmetic/Research/Step4Compression/S4Q/QuotientCovolume.lean"])
METADATA = frozenset(["verification/step4-pr333/M36_REPAIRS.json","verification/step4-pr333/M36_REPAIR_NOTES.md","verification/step4-pr333/m36_policy.py","verification/step4-pr333/verify_m36.py","verification/step4-pr333/replay_m36.py","verification/step4-pr333/test_m36.py",".github/workflows/step4-pr333-m36-repair.yml"])
SCOPE_COUNTS = {"original": 42, "continuation": 11}
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})

def require(ok, message):
    if not ok:
        raise ValueError(message)

def validate_ledger(r):
    require(r["schema"] == "STEP4_PR333_M36_REPAIR_V1", "schema")
    require(r["status"] == "REPAIR_CANDIDATE_UNCOMPILED"
            and r["proof_authority"] is False
            and r["supplier_promotions"] == 0
            and r["original_contract_units"] == 186
            and r["original_parent_contracts"] == 155
            and r["qualification"] == "STOCK_PROVISIONAL_ONLY"
            and r["dependency_closure"] == r["alternate_kernel"] == "PENDING", "authority")
    require(r["parent_m29"] == PARENT and r["source_repair_commit"] == PATCH
            and r["source_repair_tree"] == PATCH_TREE, "source pins")
    require(r["diagnostic_run"] == 46888300793 and r["diagnostic_jobs"] == {
        "source":143485205045,"generic_original":143490154038,
        "generic_continuation":143490154052,"native_original":143490154160,
        "compact_population":143490153915}, "diagnostic pins")
    require(r["scope_counts"] == SCOPE_COUNTS and r["expected_statement_changes"] == 0, "scope")
    require(set(r["changed_sources"]) == REPAIRS and set(r["metadata_paths"]) == METADATA
            and len(r["metadata_paths"]) == len(METADATA), "path inventory")
    for record in r["changed_sources"].values():
        require(re.fullmatch(r"[a-f0-9]{40}", record["old_blob"]) is not None
                and re.fullmatch(r"[a-f0-9]{40}", record["new_blob"]) is not None
                and record["old_blob"] != record["new_blob"], "repair blob record")

def check_delta(rows, status, paths):
    expected = {(status, p) for p in paths}
    actual = [tuple(row.split("\t")) for row in rows.splitlines()]
    require(len(actual) == len(expected) and set(actual) == expected, "exact delta")

def check_headers(path, before, after):
    # Lexical guard only; the kernel expected-type challenge is separate.
    pattern = r"^(?:private )?theorem\s+.*?(?=\s*:=\s*by)"
    orig = re.findall(pattern, before, re.M | re.S)
    amended = re.findall(pattern, after, re.M | re.S)
    if path.endswith("/GreedySelection.lean"):
        require(sum(h.count("(n i-bad i : ℕ)") for h in orig) == 1, "tail statement site")
        orig = [h.replace("(n i-bad i : ℕ)", "((n i:ℝ)-(bad i:ℝ))") for h in orig]
    if path.endswith(("/BlockSpectrum.lean", "/IsotypicSpectrum.lean")):
        orig = [h.replace("hλ", "«hλ»") for h in orig]
    require(bool(orig) and orig == amended, "declaration header delta: " + path)

def parse_axiom_report(root, txt):
    """Only parse the one exact root report. Fail closed on unknown or malformed names.
    The two observed universe-annotated forms normalize only to their exact canonical
    names. The replay turns pp.universes off immediately before #print axioms.
    """
    prefix = "'" + root + "'"
    starts = list(re.finditer(r"(?m)^" + re.escape(prefix) + r" (?:depends on axioms:|does not depend on any axioms)", txt))
    if len(starts) != 1:
        return None
    tail = txt[starts[0].start():]
    zero = re.match(re.escape(prefix) + r" does not depend on any axioms[ \t]*(?:\r?\n|$)", tail)
    if zero:
        return []
    match = re.match(re.escape(prefix) + r" depends on axioms:\s*\[([^\]]*)\][ \t]*(?:\r?\n|$)", tail)
    if not match:
        return None
    tokens = [x.strip() for x in match.group(1).split(",")]
    canonical = []
    for token in tokens:
        if token in ALLOWED:
            canonical.append(token)
        else:
            decorated = re.fullmatch(r"(Classical\.choice|Quot\.sound)\.\{[A-Za-z_][A-Za-z_0-9']*\}", token)
            if not decorated:
                return None
            canonical.append(decorated.group(1))
    if len(canonical) != len(set(canonical)):
        return None
    return sorted(canonical)
