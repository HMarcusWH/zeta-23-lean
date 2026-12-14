from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
from pathlib import Path

from source_surface import (
    document_semantic_closure_view,
    exact_token_mentions,
    module_semantic_closure_view,
    scan_named_source_declarations,
)
from views import (
    DEPENDENCY_PROJECTIONS,
    ProjectionIndex,
    coverage_view,
    dependency_bridge_frontiers_view,
    dependency_cohort_atoms_view,
    dependency_cohort_overlap_view,
    dependency_kernel_atlas_view,
    dependency_kernel_quotient_view,
    dependency_projection_closure_entry,
    dependency_projection_frontiers_view,
    dependency_projection_quotients_view,
    dependency_projection_summary_view,
    dependency_signature_classes_view,
    reachability_view,
    resolve_dependency_farming_cohorts,
    resolve_dependency_quotient_config,
    theorem_claim_view,
    theorem_dependency_closure_view,
)

GRAPH = Path(__file__).resolve().parent
RHRC = GRAPH.parent
REPO = RHRC.parents[1]
GENERATED = GRAPH / "generated"
REPOSITORY_NAME = "HMarcusWH/zeta-23-lean"
REPOSITORY_ID = "rh:repository:" + REPOSITORY_NAME
FILE_CLASSES_PATH = GRAPH / "FILE_CLASSES.json"

# Relations are one logical dataset stored as 16 fixed shards keyed on the
# first hex digit of the sha256 relation id. Each shard is id-sorted, so
# concatenating the shards in key order gives the single sorted relation
# stream (the former relations.jsonl) byte for byte. The split keeps every
# file far below GitHub's 100 MiB per-file limit.
RELATION_SHARD_KEYS = "0123456789abcdef"
RELATION_SHARD_DIR = "research/RHRC/graph/generated/relations"
RELATION_SHARD_PATHS = [
    f"{RELATION_SHARD_DIR}/relations-{key}.jsonl" for key in RELATION_SHARD_KEYS
]
LEGACY_RELATIONS_PATH = "research/RHRC/graph/generated/relations.jsonl"
RELATION_SHARD_MAX_BYTES = 50 * 1024 * 1024
RELATION_ID_PREFIX = "rh:rel:"

DECLARED_GENERATED_PRODUCTS = [
    "research/RHRC/graph/generated/repository_files.jsonl",
    "research/RHRC/graph/generated/lean_modules.jsonl",
    "research/RHRC/graph/generated/registry_nodes.jsonl",
    "research/RHRC/graph/generated/lean_declarations.jsonl",
    "research/RHRC/graph/generated/lean_source_declarations.jsonl",
    *RELATION_SHARD_PATHS,
    "research/RHRC/graph/generated/THEOREM_CLAIM_MAP.json",
    "research/RHRC/graph/generated/THEOREM_DEPENDENCY_CLOSURE.json",
    "research/RHRC/graph/generated/DEPENDENCY_KERNEL_ATLAS.json",
    "research/RHRC/graph/generated/DEPENDENCY_COHORT_OVERLAP.json",
    "research/RHRC/graph/generated/DEPENDENCY_SIGNATURE_CLASSES.json",
    "research/RHRC/graph/generated/DEPENDENCY_COHORT_ATOMS.json",
    "research/RHRC/graph/generated/DEPENDENCY_KERNEL_QUOTIENT.json",
    "research/RHRC/graph/generated/DEPENDENCY_BRIDGE_FRONTIERS.json",
    "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_SUMMARY.json",
    "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_QUOTIENTS.json",
    "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_FRONTIERS.json",
    "research/RHRC/graph/generated/REPOSITORY_COVERAGE.json",
    "research/RHRC/graph/generated/ENTRYPOINT_REACHABILITY.json",
    "research/RHRC/graph/generated/UNRESOLVED_GRAPH_ITEMS.json",
    "research/RHRC/graph/generated/MODULE_SEMANTIC_CLOSURE.json",
    "research/RHRC/graph/generated/DOCUMENT_SEMANTIC_CLOSURE.json",
]


def _load_source_only_shards():
    path = RHRC / "integration" / "source_only_shards.py"
    spec = importlib.util.spec_from_file_location("rhrc_source_only_shards", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load source-only shard layout from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The source-only candidate dependency receipt is sharded the same way as the
# relations (16 fixed shards; see integration/source_only_shards.py).
SOURCE_ONLY_SHARDS = _load_source_only_shards()


def _load_registered_shards():
    path = RHRC / "integration" / "registered_dependency_shards.py"
    spec = importlib.util.spec_from_file_location("rhrc_registered_dependency_shards", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load registered dependency shard layout from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


REGISTERED_SHARDS = _load_registered_shards()
DECLARED_COMPILER_GENERATED_PRODUCTS = REGISTERED_SHARDS.SHARD_PATHS

DECLARED_INTEGRATION_GENERATED_PRODUCTS = [
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_RESOLUTION.jsonl",
    "research/RHRC/integration/generated/RH_CORE_SOURCE_ONLY_THEOREMS.jsonl",
    "research/RHRC/integration/generated/SOURCE_CANDIDATE_SUMMARY.json",
    *SOURCE_ONLY_SHARDS.SHARD_PATHS,
]

DECLARED_FFBBP_GENERATED_PRODUCTS = [
    "research/RHRC/ffbbp/generated/RHKG_CANDIDATE_REDUCTION_ASSURANCE.json",
]

DECLARED_OOL_GENERATED_PRODUCTS = [
    "research/RHRC/ool/generated/RHKG_OOL_ROUTE_CONTACTS.jsonl",
    "research/RHRC/ool/generated/RHKG_OOL_PHASE_ATLAS.json",
]

DECLARED_CONTACT_QUOTIENT_GENERATED_PRODUCTS = [
    "research/RHRC/graph/generated/CONTACT_QUOTIENT_DECLARATION_DEPENDENCIES.jsonl",
    "research/RHRC/graph/generated/CONTACT_QUOTIENT_VIEW.json",
]

ALL_DECLARED_GENERATED_PRODUCTS = (
    DECLARED_GENERATED_PRODUCTS
    + DECLARED_COMPILER_GENERATED_PRODUCTS
    + DECLARED_CONTACT_QUOTIENT_GENERATED_PRODUCTS
    + DECLARED_INTEGRATION_GENERATED_PRODUCTS
    + DECLARED_FFBBP_GENERATED_PRODUCTS
    + DECLARED_OOL_GENERATED_PRODUCTS
)

GENERATED_PRODUCT_PRODUCER = {
    **{path: "research/RHRC/tools/lean_dependency_extract.py"
       for path in DECLARED_COMPILER_GENERATED_PRODUCTS},
    **{
        path: "research/RHRC/graph/build.py"
        for path in DECLARED_GENERATED_PRODUCTS
    },
    **{
        path: (
            "research/RHRC/graph/contact_quotient_dependency_extract.py"
            if path.endswith("CONTACT_QUOTIENT_DECLARATION_DEPENDENCIES.jsonl")
            else "research/RHRC/graph/contact_quotient_view.py"
        )
        for path in DECLARED_CONTACT_QUOTIENT_GENERATED_PRODUCTS
    },
    **{
        path: (
            "research/RHRC/integration/source_only_dependency_extract.py"
            if path in SOURCE_ONLY_SHARDS.SHARD_PATHS
            else "research/RHRC/integration/candidate_exactify.py"
        )
        for path in DECLARED_INTEGRATION_GENERATED_PRODUCTS
    },
    **{
        path: "research/RHRC/ffbbp/rhkg_assurance.py"
        for path in DECLARED_FFBBP_GENERATED_PRODUCTS
    },
    **{
        path: "research/RHRC/ool/rhkg_phase_atlas.py"
        for path in DECLARED_OOL_GENERATED_PRODUCTS
    },
}

CLAIM_REGISTRY = "research/RHRC/CLAIM_REGISTRY.json"
ROUTE_REGISTRY = "research/RHRC/routes/ROUTE_REGISTRY.json"
PROMOTED_BINDINGS = "research/RHRC/R003_PROMOTED_BINDINGS.json"
CLAIM_BINDINGS_LEAN = "Zeta23/CCM/ClaimBindings.lean"
REGISTERED_BINDINGS = "research/RHRC/REGISTERED_THEOREM_BINDINGS.json"
REGISTERED_BINDINGS_LEAN = "Zeta23/RHRC/RegisteredClaimBindings.lean"
COMPILER_DEPENDENCIES = "research/RHRC/graph/compiler/REGISTERED_DECLARATION_DEPENDENCIES.jsonl"
DEPENDENCY_FARMING_COHORTS = "research/RHRC/graph/DEPENDENCY_FARMING_COHORTS.json"
DEPENDENCY_QUOTIENT_CONFIG = "research/RHRC/graph/DEPENDENCY_QUOTIENT_CONFIG.json"
POST259_KERNEL_RECEIPT = "research/RHRC/receipts/RHKG_POST259_KERNEL_FIRST_CONTACT_2026_09_24.json"
POST260_QUOTIENT_RECEIPT = "research/RHRC/receipts/RHKG_POST260_QUOTIENT_FRONTIER_FIRST_CONTACT_2026_09_24.json"
BOUNDARY = "research/RHRC/BOUNDARY.json"
SEMANTIC_CLOSURE_CONFIG = "research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json"


def _load_shared_lean_parser():
    path = RHRC / "tools" / "lean_imports.py"
    spec = importlib.util.spec_from_file_location("rhrc_lean_imports", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load shared Lean import parser from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


LEAN_PARSER = _load_shared_lean_parser()
IMPORT_MODULES = LEAN_PARSER.import_modules
STRIP_LEAN_COMMENTS = LEAN_PARSER.strip_lean_comments


def worktree_blobs(paths: list[str]) -> dict[str, str]:
    """Hash the working files with Git's clean filters, including unstaged edits."""
    result = {}
    batch = []
    size = 0

    def flush():
        output = subprocess.check_output(
            ["git", "hash-object", "--", *batch], cwd=REPO, stderr=subprocess.PIPE
        )
        hashes = output.decode("ascii").splitlines()
        if len(hashes) != len(batch) or any(
            not re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", h) for h in hashes
        ):
            raise RuntimeError("incomplete or malformed git hash-object batch")
        result.update(zip(batch, hashes, strict=True))

    for path in paths:
        # Keep argv well below process limits, including pointer overhead.
        length = len(os.fsencode(path)) + 16
        if batch and size + length > 16 * 1024:
            flush()
            batch.clear()
            size = 0
        batch.append(path)
        size += length
    if batch:
        flush()
    return result


def tracked_files() -> list[str]:
    raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=REPO)
    tracked = {p.decode("utf-8") for p in raw.split(b"\0") if p}
    if LEGACY_RELATIONS_PATH in tracked:
        raise RuntimeError(
            f"{LEGACY_RELATIONS_PATH} is still tracked; relations are sharded "
            f"under {RELATION_SHARD_DIR}/, so git rm the monolithic file"
        )
    if SOURCE_ONLY_SHARDS.LEGACY_PATH in tracked:
        raise RuntimeError(
            f"{SOURCE_ONLY_SHARDS.LEGACY_PATH} is still tracked; the receipt is "
            f"sharded under {SOURCE_ONLY_SHARDS.SHARD_DIR}/, so git rm the monolithic file"
        )
    # Generated RHKG products belong to physical coverage even during the
    # first bootstrap before they have been added to Git.
    tracked.update(ALL_DECLARED_GENERATED_PRODUCTS)
    return sorted(tracked)


def load_compiler_dependency_receipt() -> list[dict]:
    path = REPO / COMPILER_DEPENDENCIES
    rows: list[dict] = []
    allowed_roles = {
        "REGISTERED_CLAIM_ROOT",
        "LOCAL_DEPENDENCY",
        "EXTERNAL_BOUNDARY",
    }
    for number, row in enumerate(REGISTERED_SHARDS.load_rows(REPO), start=1):
        if row.get("schema_version") != "RHKG-phase2b-compiler-dependencies-0.4":
            raise RuntimeError(
                f"{path}:{number}: compiler dependency receipt is not Phase 2B current"
            )
        if row.get("graph_role") not in allowed_roles:
            raise RuntimeError(
                f"{path}:{number}: invalid compiler graph role {row.get('graph_role')!r}"
            )
        scope = row.get("repository_scope")
        role = row.get("graph_role")
        module = row.get("module")
        if scope not in {"LOCAL", "EXTERNAL"}:
            raise RuntimeError(
                f"{path}:{number}: invalid repository scope {scope!r}"
            )
        if scope == "LOCAL" and role == "EXTERNAL_BOUNDARY":
            raise RuntimeError(f"{path}:{number}: local declaration marked external boundary")
        if scope == "EXTERNAL" and role != "EXTERNAL_BOUNDARY":
            raise RuntimeError(f"{path}:{number}: external declaration has non-boundary role")
        if scope == "LOCAL" and not (
            isinstance(module, str) and (module == "Zeta23" or module.startswith("Zeta23."))
        ):
            raise RuntimeError(
                f"{path}:{number}: local declaration has non-Zeta23 module {module!r}"
            )
        if role == "REGISTERED_CLAIM_ROOT":
            if not isinstance(row.get("registered_claim_id"), str):
                raise RuntimeError(
                    f"{path}:{number}: registered root lacks registered_claim_id"
                )
        elif "registered_claim_id" in row:
            raise RuntimeError(
                f"{path}:{number}: non-root declaration carries registered_claim_id"
            )
        deps = row.get("dependencies")
        if not isinstance(deps, list):
            raise RuntimeError(f"{path}:{number}: dependencies is not a list")
        seen_deps: set[str] = set()
        for dep in deps:
            constant = dep.get("constant")
            if not isinstance(constant, str) or not constant:
                raise RuntimeError(f"{path}:{number}: invalid dependency constant")
            if constant in seen_deps:
                raise RuntimeError(
                    f"{path}:{number}: duplicate dependency constant {constant}"
                )
            seen_deps.add(constant)
            flags = (
                dep.get("used_in_type"),
                dep.get("used_in_value"),
                dep.get("used_in_structure"),
            )
            if not all(isinstance(flag, bool) for flag in flags) or not any(flags):
                raise RuntimeError(
                    f"{path}:{number}: invalid dependency channel flags for {constant}"
                )
        rows.append(row)
    if not rows:
        raise RuntimeError("compiler dependency receipt is empty")
    names = [row["declaration"] for row in rows]
    if len(set(names)) != len(names):
        raise RuntimeError("duplicate declarations in compiler dependency receipt")
    known = set(names)
    for row in rows:
        for dep in row["dependencies"]:
            if dep["constant"] not in known:
                raise RuntimeError(
                    f"compiler receipt dependency target missing metadata: "
                    f"{row['declaration']} -> {dep['constant']}"
                )
    return sorted(rows, key=lambda row: row["declaration"])


def load_classification_contract() -> dict:
    return json.loads(FILE_CLASSES_PATH.read_text(encoding="utf-8"))


def classify(path: str, contract: dict) -> tuple[str, str, str]:
    for rule in contract["rules"]:
        if re.search(rule["pattern"], path):
            return rule["file_class"], rule["trust_zone"], rule["id"]
    return contract["unknown_class"], contract["unknown_trust_zone"], "no_matching_rule"


def file_id(path: str) -> str:
    return "rh:file:" + path


def module_id(module: str) -> str:
    return "rh:module:" + module


def claim_id(claim: str) -> str:
    return "rh:claim:" + claim


def route_id(route: str) -> str:
    return "rh:route:" + route


def declaration_id(declaration: str) -> str:
    return "rh:decl:" + declaration


def module_name(path: str) -> str:
    if path == "Zeta23.lean":
        return "Zeta23"
    if path in {
        "Zeta23WindowArithmetic/ProvedInputs.lean",
        "Zeta23WindowArithmetic/PrincipalNormalization.lean",
        "Zeta23WindowArithmetic/WindowExtraction.lean",
        "Zeta23WindowArithmetic/PrincipalWindowSupply.lean",
    }:
        return path[:-5].replace("/", ".")
    if path.startswith(("Zeta23/", "Zeta23Arithmetic/")) and path.endswith(".lean"):
        return path[:-5].replace("/", ".")
    if path.startswith("comparator/") and path.endswith(".lean"):
        return path[len("comparator/"):-5].replace("/", ".")
    raise ValueError(f"no Lean module mapping for {path}")


def relation(
    kind: str,
    source: str,
    target: str,
    provenance: str,
    metadata: dict | None = None,
) -> dict:
    # Relation identity is conceptual: provenance describes the evidence for the
    # edge, but does not split one (kind, source, target) relation into multiple
    # graph identities. This matches GRAPH_CONTRACT.md.
    digest = hashlib.sha256(
        f"{kind}|{source}|{target}".encode("utf-8")
    ).hexdigest()
    row = {
        "id": "rh:rel:" + digest,
        "type": "Relation",
        "kind": kind,
        "source": source,
        "target": target,
        "provenance": provenance,
    }
    if metadata:
        row.update(metadata)
    return row


def _jsonl(rows: list[dict]) -> bytes:
    ordered = sorted(rows, key=lambda r: r["id"])
    text = "".join(
        json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
        for row in ordered
    )
    return text.encode("utf-8")


def relation_shard_key(rel_id: str) -> str:
    digest = rel_id[len(RELATION_ID_PREFIX):]
    if (
        not rel_id.startswith(RELATION_ID_PREFIX)
        or len(digest) != 64
        or any(ch not in RELATION_SHARD_KEYS for ch in digest)
    ):
        raise RuntimeError(f"malformed relation id: {rel_id!r}")
    return digest[0]


def iter_relation_shards(rows: list[dict]):
    buckets: dict[str, list[dict]] = {key: [] for key in RELATION_SHARD_KEYS}
    for row in rows:
        buckets[relation_shard_key(row["id"])].append(row)
    # Every shard is emitted, even an empty one, so the declared file set is
    # independent of the relation content.
    for key, path in zip(RELATION_SHARD_KEYS, RELATION_SHARD_PATHS, strict=True):
        yield path, _jsonl(buckets.pop(key))


def render_relation_shards(rows: list[dict]) -> dict[str, bytes]:
    return dict(iter_relation_shards(rows))


def _pretty(obj: dict) -> bytes:
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def _subject_digest(repo_files: list[dict]) -> str:
    h = hashlib.sha256()
    for row in sorted(repo_files, key=lambda r: r["path"]):
        if row["generated_product"]:
            continue
        h.update(row["path"].encode("utf-8"))
        h.update(b"\0")
        h.update((row["git_blob"] or "").encode("ascii"))
        h.update(b"\n")
    return h.hexdigest()


def repository_inventory() -> list[dict]:
    contract = load_classification_contract()
    paths = tracked_files()
    generated_set = set(ALL_DECLARED_GENERATED_PRODUCTS)

    blobs = worktree_blobs([path for path in paths if path not in generated_set])
    repo_files: list[dict] = []
    for path in paths:
        cls, trust, rule_id = classify(path, contract)
        generated = path in generated_set
        blob = None if generated else blobs[path]
        locator = {"repository": REPOSITORY_NAME, "path": path}
        if blob is not None:
            locator["blob_sha"] = blob
        else:
            locator["generated_product"] = True
        repo_files.append(
            {
                "id": file_id(path),
                "type": "RepoFile",
                "path": path,
                "file_class": cls,
                "trust_zone": trust,
                "classification_rule": rule_id,
                "generated_product": generated,
                "git_blob": blob,
                "source_locator": locator,
            }
        )

    return repo_files


def source_inventory(repo_files: list[dict]):
    by_path = {row["path"]: row for row in repo_files}
    lean_paths = sorted(
        row["path"]
        for row in repo_files
        if row["file_class"] in {"LEAN_SOURCE", "LEAN_ROOT"}
    )
    local_by_module: dict[str, str] = {}
    for path in lean_paths:
        name = module_name(path)
        if name in local_by_module:
            raise RuntimeError(
                f"duplicate local Lean module {name}: {local_by_module[name]} and {path}"
            )
        local_by_module[name] = path

    import_map: dict[str, list[str]] = {}
    external_imports: set[str] = set()
    source_declarations: list[dict] = []
    for name, path in sorted(local_by_module.items()):
        text = (REPO / path).read_text(encoding="utf-8")
        imports = IMPORT_MODULES(text)
        import_map[name] = imports
        external_imports.update(dep for dep in imports if dep not in local_by_module)

        source = by_path[path]
        source_declarations.extend(
            scan_named_source_declarations(
                path=path,
                module=name,
                trust_zone=source["trust_zone"],
                source_locator=source["source_locator"],
                text=text,
                strip_comments=STRIP_LEAN_COMMENTS,
            )
        )

    lean_modules: list[dict] = []
    for name, path in sorted(local_by_module.items()):
        source = by_path[path]
        lean_modules.append(
            {
                "id": module_id(name),
                "type": "LeanModule",
                "module": name,
                "repository_scope": "LOCAL",
                "file_id": source["id"],
                "path": path,
                "trust_zone": source["trust_zone"],
                "source_locator": source["source_locator"],
            }
        )
    for name in sorted(external_imports):
        lean_modules.append(
            {
                "id": module_id(name),
                "type": "LeanModule",
                "module": name,
                "repository_scope": "EXTERNAL",
                "authority_role": "EXPLICIT_EXTERNAL_IMPORT_TARGET",
            }
        )

    return by_path, local_by_module, lean_modules, import_map, external_imports, source_declarations


def compiler_boundary_modules(compiler_receipt):
    return sorted({row["module"] for row in compiler_receipt
                   if row.get("repository_scope") == "EXTERNAL" and row.get("module")})


def module_inventory_with_compiler(lean_modules, compiler_receipt):
    """Use the same module population for production and its input check.

    Compiler boundary modules are not necessarily explicit source imports.
    Preserve that distinction, and do not mutate the source-only inventory.
    """
    modules = list(lean_modules)
    existing = {row["module"] for row in modules}
    for name in compiler_boundary_modules(compiler_receipt):
        if name not in existing:
            modules.append({
                "id": module_id(name), "type": "LeanModule", "module": name,
                "repository_scope": "EXTERNAL",
                "authority_role": "COMPILER_EXTERNAL_BOUNDARY_MODULE",
            })
            existing.add(name)
    return modules


def build_records(repo_files=None, inventory=None) -> dict[str, object]:
    if repo_files is None:
        repo_files = repository_inventory()
    if inventory is None:
        inventory = source_inventory(repo_files)
    by_path, local_by_module, lean_modules, import_map, external_imports, source_declarations = inventory
    claims_data = json.loads((REPO / CLAIM_REGISTRY).read_text(encoding="utf-8"))
    routes_data = json.loads((REPO / ROUTE_REGISTRY).read_text(encoding="utf-8"))
    promoted_data = json.loads((REPO / PROMOTED_BINDINGS).read_text(encoding="utf-8"))
    registered_binding_data = json.loads(
        (REPO / REGISTERED_BINDINGS).read_text(encoding="utf-8")
    )
    semantic_closure_config = json.loads(
        (REPO / SEMANTIC_CLOSURE_CONFIG).read_text(encoding="utf-8")
    )
    if semantic_closure_config.get("schema_version") != "RHKG-final-semantic-closure-config-1.0":
        raise RuntimeError("semantic closure config schema drift")
    if semantic_closure_config.get("terminal_claim") != "RH_OPEN":
        raise RuntimeError("semantic closure config does not preserve RH_OPEN")
    if semantic_closure_config.get("graph_theorem_promotion") is not False:
        raise RuntimeError("semantic closure config attempts theorem promotion")
    dependency_farming_config = json.loads(
        (REPO / DEPENDENCY_FARMING_COHORTS).read_text(encoding="utf-8")
    )
    dependency_quotient_config = json.loads(
        (REPO / DEPENDENCY_QUOTIENT_CONFIG).read_text(encoding="utf-8")
    )
    compiler_receipt = load_compiler_dependency_receipt()
    # Keep syntactic module imports and compiler dependency-boundary modules
    # semantically distinct. A constant originating in an external module does
    # not imply that a local source file directly imports that module.
    lean_modules = module_inventory_with_compiler(lean_modules, compiler_receipt)
    promoted_ids = {row["id"] for row in promoted_data["bindings"]}
    known_routes = {r["route_id"] for r in routes_data["routes"]}
    known_claims = {c["id"] for c in claims_data["claims"]}
    claim_by_id = {c["id"]: c for c in claims_data["claims"]}

    registry_nodes: list[dict] = [
        {
            "id": REPOSITORY_ID,
            "type": "Repository",
            "repository": REPOSITORY_NAME,
            "authority_role": "CONTAINER_ONLY",
        }
    ]

    artifact_type_by_class = {
        "CONTROL_STATE": "ControlObject",
        "FROZEN_RESEARCH_DELTA": "HistoricalDelta",
        "FROZEN_OBSTRUCTION_DELTA": "HistoricalDelta",
        "FROZEN_DEAD_ROUTE_DELTA": "HistoricalDelta",
        "RESEARCH_EXECUTABLE": "ResearchExecutable",
        "RESEARCH_FIXTURE": "Fixture",
        "CI_WORKFLOW": "WorkflowDefinition",
        "DOCUMENTATION": "Document",
        "LIVING_SSOT": "Document",
    }
    for source in repo_files:
        artifact_type = artifact_type_by_class.get(source["file_class"])
        if artifact_type is None:
            continue
        prefix = {
            "ControlObject": "control",
            "HistoricalDelta": "historical-delta",
            "ResearchExecutable": "research-executable",
            "Fixture": "fixture",
            "WorkflowDefinition": "workflow-definition",
            "Document": "document",
        }[artifact_type]
        node = {
            "id": f"rh:{prefix}:{source['path']}",
            "type": artifact_type,
            "path": source["path"],
            "file_id": source["id"],
            "file_class": source["file_class"],
            "trust_zone": source["trust_zone"],
            "source_locator": source["source_locator"],
        }
        if artifact_type == "Document":
            node["authority_role"] = "SOURCE_BACKED_DOCUMENT"
            node["document_role"] = semantic_closure_config.get(
                "living_ssot_roles", {}
            ).get(
                source["path"],
                semantic_closure_config["default_document_role"],
            )
        registry_nodes.append(node)
    for claim in claims_data["claims"]:
        registry_nodes.append(
            {
                "id": claim_id(claim["id"]),
                "type": "RegisteredClaim",
                "claim_id": claim["id"],
                "authority_role": "NORMALIZED_MIRROR",
                "source_authority": CLAIM_REGISTRY,
                "projection": claim,
            }
        )
    for route in routes_data["routes"]:
        registry_nodes.append(
            {
                "id": route_id(route["route_id"]),
                "type": "Route",
                "route_id": route["route_id"],
                "authority_role": "NORMALIZED_MIRROR",
                "source_authority": ROUTE_REGISTRY,
                "projection": route,
            }
        )

    lean_declarations: list[dict] = []
    declaration_by_name: dict[str, dict] = {}
    root_binding_by_theorem = {
        row["theorem"]: row for row in registered_binding_data["bindings"]
    }
    receipt_root_names = {
        row["declaration"]
        for row in compiler_receipt
        if row.get("graph_role") == "REGISTERED_CLAIM_ROOT"
    }
    if receipt_root_names != set(root_binding_by_theorem):
        raise RuntimeError(
            "compiler receipt registered-root drift; "
            f"missing={sorted(set(root_binding_by_theorem) - receipt_root_names)} "
            f"extra={sorted(receipt_root_names - set(root_binding_by_theorem))}"
        )

    for compiler_row in compiler_receipt:
        theorem = compiler_row["declaration"]
        scope = compiler_row["repository_scope"]
        role = compiler_row["graph_role"]
        source_module = compiler_row.get("module")
        record = {
            "id": declaration_id(theorem),
            "type": "LeanDeclaration",
            "declaration": theorem,
            "module": source_module,
            "repository_scope": scope,
            "graph_role": role,
            "declaration_kind": compiler_row["declaration_kind"],
            "private_or_internal": compiler_row["private_or_internal"],
        }

        if scope == "LOCAL":
            if not source_module or source_module not in local_by_module:
                raise RuntimeError(
                    f"compiler-local declaration has no indexed local module: "
                    f"{theorem} -> {source_module!r}"
                )
            source_path = local_by_module[source_module]
            source = by_path[source_path]
            record.update(
                {
                    "module_id": module_id(source_module),
                    "source_path": source_path,
                    "source_file_id": source["id"],
                    "source_locator": source["source_locator"],
                }
            )
        elif scope == "EXTERNAL":
            if role != "EXTERNAL_BOUNDARY":
                raise RuntimeError(
                    f"external compiler declaration has non-boundary role: {theorem} -> {role}"
                )
            record["module_id"] = module_id(source_module) if source_module else None
        else:
            raise RuntimeError(f"unknown compiler declaration scope {scope!r}")

        if role == "REGISTERED_CLAIM_ROOT":
            binding = root_binding_by_theorem.get(theorem)
            if binding is None:
                raise RuntimeError(f"compiler root is not registered: {theorem}")
            source_path = binding["source"]
            expected_module = module_name(source_path)
            if source_module != expected_module:
                raise RuntimeError(
                    f"compiler/registry module drift for {binding['id']}: "
                    f"{source_module!r} != {expected_module!r}"
                )
            record.update(
                {
                    "binding_scope": "REGISTERED_PROVED",
                    "authority_role": "REGISTERED_CLAIM_DECLARATION",
                    "binding_source": REGISTERED_BINDINGS,
                    "compiler_binding_source": REGISTERED_BINDINGS_LEAN,
                    "historical_r003_promoted": binding["id"] in promoted_ids,
                }
            )
        elif role == "LOCAL_DEPENDENCY":
            if scope != "LOCAL":
                raise RuntimeError(f"LOCAL_DEPENDENCY is not local: {theorem}")
            record["authority_role"] = "DEPENDENCY_DECLARATION"
        elif role == "EXTERNAL_BOUNDARY":
            record["authority_role"] = "EXTERNAL_BOUNDARY_DECLARATION"
        else:
            raise RuntimeError(f"unknown compiler graph role {role!r}")

        if theorem in declaration_by_name:
            raise RuntimeError(f"duplicate compiler Lean declaration: {theorem}")
        lean_declarations.append(record)
        declaration_by_name[theorem] = record

    relations_by_key: dict[tuple[str, str, str], dict] = {}

    def add_rel(
        kind: str,
        source: str,
        target: str,
        provenance: str,
        metadata: dict | None = None,
    ) -> None:
        key = (kind, source, target)
        existing = relations_by_key.get(key)
        if existing is not None:
            if existing["provenance"] != provenance:
                raise RuntimeError(
                    "conflicting provenance for conceptual relation "
                    f"{kind} {source} -> {target}: "
                    f"{existing['provenance']} vs {provenance}"
                )
            if metadata:
                for field, value in metadata.items():
                    if existing.get(field) != value:
                        raise RuntimeError(
                            f"conflicting relation metadata for {kind} {source} -> {target}"
                        )
            return
        relations_by_key[key] = relation(
            kind, source, target, provenance, metadata=metadata
        )

    for source in repo_files:
        add_rel("CONTAINS", REPOSITORY_ID, source["id"], "GIT_EXACT")
        if source["generated_product"]:
            add_rel(
                "GENERATED_BY",
                source["id"],
                file_id(GENERATED_PRODUCT_PRODUCER[source["path"]]),
                "GIT_EXACT",
            )

    add_rel(
        "GOVERNED_BY",
        REPOSITORY_ID,
        file_id("research/RHRC/graph/CONSTITUTION.md"),
        "GIT_EXACT",
    )

    for node in registry_nodes:
        if node["type"] in {
            "ControlObject",
            "HistoricalDelta",
            "ResearchExecutable",
            "Fixture",
            "WorkflowDefinition",
            "Document",
        }:
            add_rel("LOCATED_AT", node["id"], node["file_id"], "GIT_EXACT")

    for name, path in sorted(local_by_module.items()):
        add_rel("LOCATED_AT", module_id(name), file_id(path), "GIT_EXACT")
        for dep in import_map[name]:
            add_rel("IMPORTS", module_id(name), module_id(dep), "GIT_EXACT")

    for source_decl in source_declarations:
        add_rel(
            "SOURCE_DECLARES",
            source_decl["module_id"],
            source_decl["id"],
            "LEAN_SOURCE_EXACT",
        )

    for claim in claims_data["claims"]:
        cid = claim_id(claim["id"])
        add_rel("MIRRORS", cid, file_id(CLAIM_REGISTRY), "REGISTRY_EXACT")
        add_rel("REGISTERED_IN", cid, file_id(CLAIM_REGISTRY), "REGISTRY_EXACT")
        if claim.get("route") in known_routes:
            add_rel("PART_OF_ROUTE", cid, route_id(claim["route"]), "REGISTRY_EXACT")

    for route in routes_data["routes"]:
        rid = route_id(route["route_id"])
        add_rel("MIRRORS", rid, file_id(ROUTE_REGISTRY), "REGISTRY_EXACT")
        add_rel("REGISTERED_IN", rid, file_id(ROUTE_REGISTRY), "REGISTRY_EXACT")
        for cid_raw in route.get("claim_ids", []):
            if cid_raw in known_claims:
                add_rel("PART_OF_ROUTE", claim_id(cid_raw), rid, "REGISTRY_EXACT")

    document_nodes = [node for node in registry_nodes if node["type"] == "Document"]
    known_claim_ids = {claim["id"] for claim in claims_data["claims"]}
    known_route_ids = {route["route_id"] for route in routes_data["routes"]}
    for document in document_nodes:
        text = (REPO / document["path"]).read_text(encoding="utf-8")
        for mentioned_claim in exact_token_mentions(text, known_claim_ids):
            add_rel(
                "MENTIONS",
                document["id"],
                claim_id(mentioned_claim),
                "TEXTUAL_HINT",
            )
        for mentioned_route in exact_token_mentions(text, known_route_ids):
            add_rel(
                "MENTIONS",
                document["id"],
                route_id(mentioned_route),
                "TEXTUAL_HINT",
            )

    for declaration in lean_declarations:
        if declaration["repository_scope"] != "LOCAL":
            continue
        provenance = (
            "REGISTRY_EXACT"
            if declaration["graph_role"] == "REGISTERED_CLAIM_ROOT"
            else "LEAN_ENV_EXACT"
        )
        add_rel(
            "DECLARES",
            declaration["module_id"],
            declaration["id"],
            provenance,
        )

    for binding in registered_binding_data["bindings"]:
        add_rel(
            "PROVES",
            declaration_id(binding["theorem"]),
            claim_id(binding["id"]),
            "REGISTRY_EXACT",
        )

    for compiler_row in compiler_receipt:
        source = declaration_id(compiler_row["declaration"])
        for dep in compiler_row["dependencies"]:
            add_rel(
                "USES_CONSTANT",
                source,
                declaration_id(dep["constant"]),
                "LEAN_ENV_EXACT",
                metadata={
                    "used_in_type": dep["used_in_type"],
                    "used_in_value": dep["used_in_value"],
                    "used_in_structure": dep["used_in_structure"],
                },
            )

    relations = list(relations_by_key.values())

    local_import_graph = {
        name: sorted(dep for dep in deps if dep in local_by_module)
        for name, deps in import_map.items()
    }

    subject_digest = _subject_digest(repo_files)
    coverage = coverage_view(
        repo_files,
        lean_modules,
        lean_declarations,
        registry_nodes,
        relations,
        subject_digest,
        ALL_DECLARED_GENERATED_PRODUCTS,
    )
    coverage["schema_version"] = "RHKG-final-closure-coverage-1.0"
    coverage["lean_source_declaration_count"] = len(source_declarations)
    coverage["source_surface_module_count"] = len(local_by_module)
    coverage["source_surface_nonempty_module_count"] = len(
        {row["module"] for row in source_declarations}
    )
    coverage["document_node_count"] = len(document_nodes)
    coverage["semantic_accounting_status"] = (
        "FILE_MODULE_DOCUMENT_AND_NAMED_SOURCE_SURFACE_CLOSED"
    )
    coverage["node_type_counts"]["LeanSourceDeclaration"] = len(source_declarations)
    coverage["node_type_counts"] = dict(sorted(coverage["node_type_counts"].items()))
    theorem_claim_map = theorem_claim_view(
        lean_declarations,
        claims_data,
        registered_binding_data,
        REGISTERED_BINDINGS_LEAN,
    )
    comparator_roots = sorted(
        name
        for name, path in local_by_module.items()
        if path.startswith("comparator/") and path.count("/") == 1
    )
    reachability = reachability_view(local_import_graph, comparator_roots)
    standalone_roles = semantic_closure_config.get("standalone_module_roles", {})
    if set(standalone_roles) != set(reachability["standalone_or_auxiliary"]):
        raise RuntimeError(
            "standalone module disposition drift; "
            f"missing={sorted(set(reachability['standalone_or_auxiliary']) - set(standalone_roles))} "
            f"extra={sorted(set(standalone_roles) - set(reachability['standalone_or_auxiliary']))}"
        )
    module_semantic_closure = module_semantic_closure_view(
        local_modules=[
            row for row in lean_modules if row["repository_scope"] == "LOCAL"
        ],
        reachability=reachability,
        source_declarations=source_declarations,
        compiler_declarations=lean_declarations,
        standalone_roles=standalone_roles,
    )
    document_semantic_closure = document_semantic_closure_view(
        document_nodes=document_nodes,
        claim_ids=known_claim_ids,
        route_ids=known_route_ids,
        repo_root=REPO,
    )
    dependency_closure = theorem_dependency_closure_view(
        compiler_receipt,
        registered_binding_data,
    )
    dependency_farming_cohorts = resolve_dependency_farming_cohorts(
        claims_data,
        registered_binding_data,
        routes_data,
        dependency_farming_config,
    )
    dependency_kernel_atlas = dependency_kernel_atlas_view(
        compiler_receipt,
        dependency_closure,
        dependency_farming_cohorts,
    )
    dependency_cohort_overlap = dependency_cohort_overlap_view(
        compiler_receipt,
        dependency_closure,
        dependency_farming_cohorts,
    )
    dependency_signature_classes = dependency_signature_classes_view(
        dependency_closure,
    )
    dependency_quotient = resolve_dependency_quotient_config(
        registered_binding_data,
        dependency_farming_cohorts,
        dependency_quotient_config,
    )
    dependency_cohort_atoms = dependency_cohort_atoms_view(
        lean_declarations,
        dependency_closure,
        dependency_quotient,
    )
    dependency_kernel_quotient = dependency_kernel_quotient_view(
        dependency_cohort_atoms,
    )
    dependency_bridge_frontiers = dependency_bridge_frontiers_view(
        compiler_receipt,
        dependency_closure,
        dependency_cohort_atoms,
        dependency_quotient,
    )
    projections = ProjectionIndex(compiler_receipt)
    dependency_projection_summary = dependency_projection_summary_view(
        projections,
        registered_binding_data,
        dependency_farming_cohorts,
    )
    dependency_projection_quotients = dependency_projection_quotients_view(
        projections,
        lean_declarations,
        registered_binding_data,
        dependency_quotient,
    )
    dependency_projection_frontiers = dependency_projection_frontiers_view(
        projections,
        registered_binding_data,
        dependency_quotient,
        dependency_projection_quotients,
    )
    unresolved = {
        "schema_version": "RHKG-final-closure-unresolved-1.0",
        "semantic_coverage_status": (
            "REPOSITORY_ACCOUNTING_CLOSED_SEMANTIC_DEEPENING_OPEN"
        ),
        "unknown_file_classes": sorted(
            row["path"] for row in repo_files if row["file_class"] == "UNKNOWN_FILE_CLASS"
        ),
        "external_import_targets": sorted(external_imports),
        "compiler_external_boundary_modules": compiler_boundary_modules(compiler_receipt),
        "standalone_or_auxiliary_modules": reachability["standalone_or_auxiliary"],
        "closed_in_final_closure_pass": [
            "all tracked files classified and indexed",
            "all local Lean files mapped to LeanModule nodes",
            "all local Lean modules receive deterministic named source-declaration discovery coverage",
            "all standalone_or_auxiliary Lean modules receive explicit reviewed dispositions",
            "all DOCUMENTATION and LIVING_SSOT files receive Document nodes and exact claim/route textual-navigation hints",
        ],
        "deferred_to_later_phases": [
            "compiler-wide local declaration census beyond the source-navigation surface and registered dependency closure",
            "multi-axis authority/current-state resolution beyond document-role indexing",
            "Git/PR/workflow provenance graph",
            "dead-route/obstruction/revival semantic graph beyond historical-delta file nodes",
            "operational concept preflight",
        ],
        "claim_firewall": "RH_OPEN",
    }

    return {
        "repo_files": repo_files,
        "lean_modules": lean_modules,
        "lean_declarations": lean_declarations,
        "lean_source_declarations": source_declarations,
        "registry_nodes": registry_nodes,
        "relations": relations,
        "coverage": coverage,
        "reachability": reachability,
        "theorem_claim_map": theorem_claim_map,
        "dependency_closure": dependency_closure,
        "dependency_kernel_atlas": dependency_kernel_atlas,
        "dependency_cohort_overlap": dependency_cohort_overlap,
        "dependency_signature_classes": dependency_signature_classes,
        "dependency_cohort_atoms": dependency_cohort_atoms,
        "dependency_kernel_quotient": dependency_kernel_quotient,
        "dependency_bridge_frontiers": dependency_bridge_frontiers,
        "dependency_projection_summary": dependency_projection_summary,
        "dependency_projection_quotients": dependency_projection_quotients,
        "dependency_projection_frontiers": dependency_projection_frontiers,
        "module_semantic_closure": module_semantic_closure,
        "document_semantic_closure": document_semantic_closure,
        "unresolved": unresolved,
    }


def iter_rendered_outputs(repo_files=None, inventory=None):
    records = build_records(repo_files, inventory)
    # Keep only the current serialized shard alive, including in --check.
    yield from iter_relation_shards(records.pop("relations"))
    yield "research/RHRC/graph/generated/repository_files.jsonl", _jsonl(records["repo_files"])
    yield "research/RHRC/graph/generated/lean_modules.jsonl", _jsonl(records["lean_modules"])
    yield "research/RHRC/graph/generated/lean_declarations.jsonl", _jsonl(records["lean_declarations"])
    yield "research/RHRC/graph/generated/lean_source_declarations.jsonl", _jsonl(records["lean_source_declarations"])
    yield "research/RHRC/graph/generated/registry_nodes.jsonl", _jsonl(records["registry_nodes"])
    yield "research/RHRC/graph/generated/REPOSITORY_COVERAGE.json", _pretty(records["coverage"])
    yield "research/RHRC/graph/generated/ENTRYPOINT_REACHABILITY.json", _pretty(records["reachability"])
    yield "research/RHRC/graph/generated/THEOREM_CLAIM_MAP.json", _pretty(records["theorem_claim_map"])
    yield "research/RHRC/graph/generated/THEOREM_DEPENDENCY_CLOSURE.json", _pretty(records["dependency_closure"])
    yield "research/RHRC/graph/generated/DEPENDENCY_KERNEL_ATLAS.json", _pretty(records["dependency_kernel_atlas"])
    yield "research/RHRC/graph/generated/DEPENDENCY_COHORT_OVERLAP.json", _pretty(records["dependency_cohort_overlap"])
    yield "research/RHRC/graph/generated/DEPENDENCY_SIGNATURE_CLASSES.json", _pretty(records["dependency_signature_classes"])
    yield "research/RHRC/graph/generated/DEPENDENCY_COHORT_ATOMS.json", _pretty(records["dependency_cohort_atoms"])
    yield "research/RHRC/graph/generated/DEPENDENCY_KERNEL_QUOTIENT.json", _pretty(records["dependency_kernel_quotient"])
    yield "research/RHRC/graph/generated/DEPENDENCY_BRIDGE_FRONTIERS.json", _pretty(records["dependency_bridge_frontiers"])
    yield "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_SUMMARY.json", _pretty(records["dependency_projection_summary"])
    yield "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_QUOTIENTS.json", _pretty(records["dependency_projection_quotients"])
    yield "research/RHRC/graph/generated/DEPENDENCY_PROJECTION_FRONTIERS.json", _pretty(records["dependency_projection_frontiers"])
    yield "research/RHRC/graph/generated/UNRESOLVED_GRAPH_ITEMS.json", _pretty(records["unresolved"])
    yield "research/RHRC/graph/generated/MODULE_SEMANTIC_CLOSURE.json", _pretty(records["module_semantic_closure"])
    yield "research/RHRC/graph/generated/DOCUMENT_SEMANTIC_CLOSURE.json", _pretty(records["document_semantic_closure"])


def rendered_outputs() -> dict[str, bytes]:
    return dict(iter_rendered_outputs())


def checked_items(outputs):
    seen = set()
    for path, data in outputs.items() if isinstance(outputs, dict) else outputs:
        if path not in DECLARED_GENERATED_PRODUCTS or path in seen:
            raise RuntimeError(f"duplicate or undeclared generated output: {path}")
        seen.add(path)
        yield path, data
    if seen != set(DECLARED_GENERATED_PRODUCTS):
        raise RuntimeError(f"missing rendered products: {sorted(set(DECLARED_GENERATED_PRODUCTS) - seen)}")


def write_outputs(outputs) -> None:
    GENERATED.mkdir(parents=True, exist_ok=True)
    # Shards are fixed by name; drop any stray file in the shard directory and
    # an untracked leftover monolith (tracked_files() already refused a
    # tracked one) so a local --write cannot leave product-set drift behind.
    shard_dir = REPO / RELATION_SHARD_DIR
    if shard_dir.exists():
        declared_shards = {REPO / path for path in RELATION_SHARD_PATHS}
        for stray in shard_dir.iterdir():
            if stray.is_file() and stray not in declared_shards:
                stray.unlink()
    (REPO / LEGACY_RELATIONS_PATH).unlink(missing_ok=True)
    for path, data in checked_items(outputs):
        target = REPO / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)


def inventory_errors() -> list[str]:
    errors: list[str] = []
    expected_paths = set(
        DECLARED_GENERATED_PRODUCTS + DECLARED_CONTACT_QUOTIENT_GENERATED_PRODUCTS
    )
    actual_paths = (
        {
            str(p.relative_to(REPO)).replace("\\", "/")
            for p in GENERATED.rglob("*")
            if p.is_file()
        }
        if GENERATED.exists()
        else set()
    )
    if actual_paths != expected_paths:
        errors.append(
            "generated product set drift: "
            f"missing={sorted(expected_paths - actual_paths)} "
            f"extra={sorted(actual_paths - expected_paths)}"
        )
    return errors


def mismatch(path: str, expected: bytes) -> list[str]:
    target = REPO / path
    if not target.is_file():
        return [f"missing generated output: {path}"]
    with target.open("rb") as f:
        for i in range(0, len(expected), 1024 * 1024):
            chunk = memoryview(expected)[i:i + 1024 * 1024]
            if f.read(len(chunk)) != chunk:
                return [f"stale generated output: {path}"]
        if f.read(1):
            return [f"stale generated output: {path}"]
    return []


def check_outputs(outputs) -> list[str]:
    errors = inventory_errors()
    for path, expected in checked_items(outputs):
        errors.extend(mismatch(path, expected))
    return errors


def check_inputs():
    """Only negative results are conclusive. Full checks still recompute every product."""
    errors = inventory_errors()
    for path in ALL_DECLARED_GENERATED_PRODUCTS:
        if not (REPO / path).is_file():
            errors.append(f"missing generated output: {path}")
    if errors:
        return errors, None, None
    files = repository_inventory()
    errors.extend(mismatch("research/RHRC/graph/generated/repository_files.jsonl", _jsonl(files)))
    if errors:
        return errors, None, None
    inventory = source_inventory(files)
    modules = module_inventory_with_compiler(inventory[2], load_compiler_dependency_receipt())
    errors.extend(mismatch("research/RHRC/graph/generated/lean_modules.jsonl", _jsonl(modules)))
    return errors, files, inventory


def main() -> int:
    parser = argparse.ArgumentParser(description="Build/check RHKG final semantic-closure products")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="regenerate checked-in products")
    group.add_argument("--check", action="store_true", help="verify checked-in products are byte-current")
    group.add_argument("--check-inputs", action="store_true", help="reject stale inputs before Lean export")
    group.add_argument("--list-products", action="store_true", help="list declared paths for transactional staging")
    args = parser.parse_args()

    if args.list_products:
        print(json.dumps(ALL_DECLARED_GENERATED_PRODUCTS))
        return 0
    if args.write:
        write_outputs(iter_rendered_outputs())
        print(f"RHKG BUILD: WROTE {len(DECLARED_GENERATED_PRODUCTS)} deterministic products")
        return 0

    errors, files, inventory = check_inputs()
    if not errors and not args.check_inputs:
        errors = check_outputs(iter_rendered_outputs(files, inventory))
    if errors:
        print("RHKG BUILD CHECK: FAIL")
        for error in errors:
            print(" -", error)
        return 1
    if args.check_inputs:
        print("RHKG preflight complete. Full recomputation still required.")
    else:
        print(f"RHKG BUILD CHECK: PASS ({len(DECLARED_GENERATED_PRODUCTS)} products byte-current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
