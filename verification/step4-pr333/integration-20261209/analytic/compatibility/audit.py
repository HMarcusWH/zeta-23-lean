"""Content audit of the authenticated Family003 import closure.

This inventories source and lexical compatibility candidates. It is not a Lean
elaborator, a whole-module compiler receipt or scientific admission evidence.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

import rellich as port

sys.path.insert(0, str(port.REPO / "verification/step4-pr333"))
import qualify_family003 as family


PATTERNS = {
    "legacy_quasi_namespace": r"\bMeasure\.QuasiMeasurePreserving\b",
    "legacy_quasi_explicit_member": r"\bMeasure\.QuasiMeasurePreserving\.\w+",
    "canonical_quasi_projection": r"\bMeasureTheory\.QuasiMeasurePreserving\.(?:measurable|absolutelyContinuous|aemeasurable|comp|ae_eq_comp)\b",
    "quasi_producing_names": r"\b\w*quasiMeasurePreserving\w*\b",
    "legacy_scalar_coordinate": r"\bcontDiff_apply\s+(?:ℝ|ℂ)\s+(?:ℝ|ℂ)\b",
    "indicator_api": r"\b(?:memLp_indicator_iff_restrict|eLpNorm_indicator_eq_eLpNorm_restrict)\b",
    "ideal_span_braces": r"\bIdeal\.span\s*\{",
}


def code_only(text):
    """Mask nested Lean comments and strings without moving source positions."""
    result = list(text)
    depth, string, index = 0, False, 0
    while index < len(text):
        if depth:
            if text.startswith("/-", index):
                result[index:index + 2] = "  "
                depth += 1
                index += 2
            elif text.startswith("-/", index):
                result[index:index + 2] = "  "
                depth -= 1
                index += 2
            else:
                if text[index] != "\n":
                    result[index] = " "
                index += 1
        elif string:
            if text[index] == "\\" and index + 1 < len(text):
                result[index:index + 2] = ["\n" if x == "\n" else " " for x in text[index:index + 2]]
                index += 2
            else:
                if text[index] == '"':
                    string = False
                if text[index] != "\n":
                    result[index] = " "
                index += 1
        elif text.startswith("/-", index):
            result[index:index + 2] = "  "
            depth = 1
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            end = len(text) if end < 0 else end
            result[index:end] = " " * (end - index)
            index = end
        elif text[index] == '"':
            result[index] = " "
            string = True
            index += 1
        else:
            index += 1
    port.require(depth == 0 and not string, "unterminated Lean comment/string in audited source")
    return "".join(result)


def singleton_candidates(module, text):
    code = code_only(text)
    rows = []
    for match in re.finditer(PATTERNS["ideal_span_braces"], code):
        depth, end = 1, match.end()
        while end < len(code) and depth:
            depth += (code[end] == "{") - (code[end] == "}")
            end += 1
        port.require(depth == 0, "unterminated Ideal.span braces in " + module)
        element = code[match.end():end - 1]
        if "\n" in element and (re.search(r"\bfun\b", element) or "*" in element):
            rows.append({"module": module, "line": text.count("\n", 0, match.start()) + 1,
                         "character_start": match.start(), "character_end": end,
                         "source_expression_sha256": port.digest(text[match.start():end].encode()),
                         "source_expression": text[match.start():end],
                         "classification": "STATIC_CANDIDATE_REQUIRES_CONTEXTUAL_PARSER_OR_COMPILER_CHECK"})
    return rows


def overlays():
    result = {}
    _, rellich = port.manifest()
    for index, row in enumerate(rellich["rows"]):
        result[row["module"]] = lambda data, i=index: port.transform(data, rellich, i)
    for row, field in ((port.frequency_manifest(), "product"),
                       (port.global_encoding_manifest(), "element"),
                       (port.smooth_tests_manifest(), "element")):
        result[row["module"]] = lambda data, r=row, f=field: port.singleton_transform(data, r, r[f])
    for row, transform in ((port.row_caps_manifest(), port.coordinate_transform),
                           (port.cusp_height_manifest(), port.cusp_height_transform),
                           (port.compact_energy_manifest(), port.compact_energy_transform),
                           (port.seed_height_manifest(), port.coordinate_family_transform),
                           (port.conjugate_cusp_manifest(), port.coordinate_family_transform)):
        result[row["module"]] = lambda data, r=row, fn=transform: fn(data, r)
    for row in (port.kubota_character_manifest(), *port.quasi_consumers_manifest()["rows"]):
        result[row["module"]] = lambda data, r=row: port.quasi_transform(data, r)
    for row in port.singleton_continuation_manifest()["rows"]:
        result[row["module"]] = lambda data, r=row: port.singleton_continuation_transform(data, r)
    return result


def audit(libraries, original, mathlib):
    # source_closure is the original qualification driver's authoritative
    # inventory. A truncated API tree or filename-only search cannot substitute.
    family.verify_upstream_sources(libraries, original)
    closure = family.source_closure(libraries)
    record = dict(original, lakefile_sha256=port.frequency_manifest()["original_config_sha256"])
    parent, effective = port.external_receipt_v9(record, {}), port.external_receipt(record, {})
    port.require(closure == record["source_sha256"], "authenticated source closure differs")
    port.require(port.git(mathlib, "rev-parse", "HEAD").decode().strip() == port.MATHLIB,
                 "audit Mathlib revision differs")
    api_path = "Mathlib/MeasureTheory/Measure/QuasiMeasurePreserving.lean"
    api_bytes = (mathlib / api_path).read_bytes()
    port.require(api_bytes == port.git(mathlib, "show", port.MATHLIB + ":" + api_path),
                 "audit Mathlib API source changed")
    transforms = overlays()
    inventory, aliases, singleton_rows = [], [], []
    totals = {epoch: Counter() for epoch in ("original", "effective")}
    imports = {}
    for module, expected in closure.items():
        raw = family.module_path(libraries, module).read_bytes()
        port.require(port.digest(raw) == expected, "source changed during audit: " + module)
        changed = transforms[module](raw) if module in transforms else raw
        port.require(port.digest(changed) == effective["effective_source_sha256"][module],
                     "reconstructed postimage differs: " + module)
        counts = {}
        for epoch, data in (("original", raw), ("effective", changed)):
            text = data.decode()
            code = code_only(text)
            counts[epoch] = {name: len(re.findall(pattern, code)) for name, pattern in PATTERNS.items()
                             if re.search(pattern, code)}
            totals[epoch].update(counts[epoch])
            if epoch == "original":
                for match in re.finditer(PATTERNS["legacy_quasi_namespace"], code):
                    line = text.count("\n", 0, match.start()) + 1
                    member = re.match(r"\.(\w+)", code[match.end():])
                    aliases.append({"module": module, "line": line,
                                    "member": member.group(1) if member else None,
                                    "classification": "DEPRECATED_DIRECT_ALIAS" if member else "DEPRECATED_TYPE_ALIAS",
                                    "action": "PRESERVE_NO_COMPILER_DEFECT_ESTABLISHED_BY_BARE_ALIAS",
                                    "source_line": text.splitlines()[line - 1]})
                imports[module] = [dep for group in re.findall(
                    r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code, re.M)
                    for dep in group.split() if dep.split(".", 1)[0] in libraries]
            else:
                singleton_rows.extend(singleton_candidates(module, text))
                if module in port.QUASI_EDITS:
                    port.require(all(before not in text for before, _, _ in port.QUASI_EDITS[module]),
                                 "unrepaired registered alias field notation: " + module)
        inventory.append({"module": module, "original_sha256": expected,
                          "effective_sha256": port.digest(changed), "pattern_counts": counts})
    visited, active, postorder = set(), set(), []

    def visit(module):
        port.require(module not in active, "cycle in authenticated source import graph")
        if module in visited:
            return
        active.add(module)
        for dependency in imports[module]:
            port.require(dependency in closure, "dependency absent from authenticated closure")
            visit(dependency)
        active.remove(module)
        visited.add(module)
        postorder.append(module)

    visit(family.PROOF_MODULE)
    port.require(visited == set(closure), "audit missed authenticated modules")
    quasi_rows = [port.kubota_character_manifest(), *port.quasi_consumers_manifest()["rows"]]
    singletons = port.singleton_continuation_manifest()
    v10_rows = quasi_rows + singletons["rows"]
    passing_sources = singletons["diagnostic"]["unchanged_original_passing_sources"]
    passed = {(row["module"], row["line"], row["source_expression_sha256"]) for row in passing_sources}
    found = {(row["module"], row["line"], row["source_expression_sha256"]) for row in singleton_rows}
    port.require(found == passed, "unqualified multiline singleton candidate appeared or disappeared")
    for row in singleton_rows:
        row["classification"] = "ORIGINAL_CONTEXTUAL_PARSER_PASS_PRESERVED_UNCHANGED"
    preflight = [m for m in postorder if m in transforms and m.startswith("OAI.")]
    port.require(preflight == [module for _, module in port.preflight_order(libraries, record)],
                 "compiler preflight does not match authenticated dependency order")
    return {"schema": "STEP4_FAMILY003_COMPATIBILITY_AUDIT_V10",
            "status": "COMPLETE_AUTHENTICATED_SOURCE_SCAN_COMPILER_QUALIFICATION_SEPARATE",
            "audit_driver_sha256": port.digest(Path(__file__).read_bytes()),
            "source_closure_driver_sha256": port.digest(Path(family.__file__).read_bytes()),
            "original_revision": record["revision"], "original_tree": record["tree"],
            "original_upstream_receipt_sha256": port.digest(port.record_bytes(record)),
            "parent_effective_inventory_sha256": port.digest(port.record_bytes(parent["effective_source_sha256"])),
            "effective_inventory_sha256": port.digest(port.record_bytes(effective["effective_source_sha256"])),
            "source_count": len(inventory), "source_counts_by_library": record["source_counts_by_library"],
            "compiler": "leanprover/lean4:v4.35.0", "mathlib_commit": port.MATHLIB,
            "pinned_mathlib_api": {"path": api_path, "sha256": port.digest(api_bytes)},
            "patterns": PATTERNS, "pattern_counts": {k: dict(sorted(v.items())) for k, v in totals.items()},
            "module_inventory": inventory, "deprecated_alias_uses": aliases,
            "v10_repaired_modules": [{"module": row["module"], "before_sha256": row["before_sha256"],
                                      "after_sha256": row["after_sha256"],
                                      "declaration_headers_literal_unchanged": row.get("declaration_headers_unchanged",
                                          row.get("declaration_headers_literal_unchanged")),
                                      "notation_only_header_changes": row.get("notation_only_header_changes", []),
                                      "replacement_count": sum(edit["count"] for edit in row["replacements"]),
                                      "classification": "CI_COMPILER_CONFIRMED" if row["module"] == port.KUBOTA_CHARACTER
                                      else "PINNED_CONTEXTUAL_PARSER_CONFIRMED_WHOLE_MODULE_PENDING"
                                      if row["module"] in port.SINGLETON_CONTINUATION_EDITS
                                      else "PINNED_API_PATTERN_CONFIRMED_WHOLE_MODULE_PENDING"}
                                     for row in v10_rows],
            "effective_multiline_singleton_candidates": singleton_rows,
            "contextual_singleton_qualification": singletons["diagnostic"],
            "edited_oai_preflight_dependency_order": preflight,
            "all_source_changes": len(transforms), "new_v10_source_changes": len(v10_rows),
            "new_v10_declaration_headers_literal_unchanged": sum(r["declaration_headers_unchanged"] for r in quasi_rows)
                + sum(r["declaration_headers_literal_unchanged"] for r in singletons["rows"]),
            "new_v10_declaration_headers_notation_refined": sum(len(r["notation_only_header_changes"])
                for r in singletons["rows"]),
            "limitations": ["Lexical matching does not elaborate receiver types or establish whole-module compilation.",
                            "The 33 multiline singleton candidates received contextual parser controls: three historical failures, 24 new failures and six preserved passing sites.",
                            "Two public headers have exact registered singleton-spelling refinements, not byte-identical headers; a separate kernel-checked rfl probe establishes the notation's unchanged meaning.",
                            "Canonical-namespace quasi-measure-preserving receivers and bare deprecated type aliases remain unchanged.",
                            "The complete Nonvanishing declaration, independent fixtures and selectors still require fresh qualification."],
            "proof_acceptance": False, "canonical_admission": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--libraries", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    libraries = {name: Path(path).resolve() for name, path in json.loads(args.libraries.read_bytes()).items()}
    report = audit(libraries, json.loads(args.upstream.read_bytes()), args.mathlib.resolve())
    with args.out.open("xb") as stream:
        stream.write(port.record_bytes(report))
    print(json.dumps({key: report[key] for key in ("schema", "source_count", "source_counts_by_library",
                     "effective_inventory_sha256", "all_source_changes", "new_v10_source_changes")}, sort_keys=True))


if __name__ == "__main__":
    main()
