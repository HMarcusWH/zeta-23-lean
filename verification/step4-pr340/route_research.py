#!/usr/bin/env python3
"""DRAFT exact source-authorized routes for inherited PR333 work on PR340.

Original workflows, matrices, proof programs and workers remain unchanged.
Eight additive copies have only closed, reproducible routing transitions.
"""

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import qualify_research as research

REPOSITORY = "HMarcusWH/zeta-23-lean"
RESEARCH_BRANCH = "research/step4-local-paths-20261212"
STAGING_REF = "refs/heads/ops/step4-pr340-qualification"
AUTH_JOB = "composition-authorization"
KEYS = ("integrated-qualification", "r2-composition", "paper", "shared",
        "s3-direct", "alternate", "canonical", "orchestrate")
ROOT_GATES = {
    "integrated-qualification": {"source-controls"}, "r2-composition": {"composition"},
    "paper": {"retained", "qualify", "isolated"}, "shared": {"retained", "qualify"},
    "s3-direct": {"direct-s3"}, "alternate": {"alternate"}, "canonical": {"producer"},
    "orchestrate": set(),
}
SIMPLE_GATE = "github.event_name != 'pull_request' || (github.event.pull_request.number == 333 && github.event.pull_request.head.repo.full_name == github.repository)"
TWO_EVENT_GATE = "github.repository == 'HMarcusWH/zeta-23-lean' && ((github.event_name == 'pull_request' && github.event.pull_request.number == 333 && github.event.pull_request.head.repo.full_name == github.repository && github.event.pull_request.head.ref == 'research/step4-closure-routes-20261201') || (github.event_name == 'push' && github.ref == 'refs/heads/research/step4-pr333-integration-20261203'))"
EVENT_GUARD = "github.repository == 'HMarcusWH/zeta-23-lean' && ((github.event_name == 'pull_request' && github.event.pull_request.number == 340 && github.event.pull_request.head.repo.full_name == github.repository && github.event.pull_request.base.repo.full_name == github.repository && github.event.pull_request.head.ref == 'research/step4-local-paths-20261212' && github.event.pull_request.base.ref == 'main') || (github.event_name == 'push' && github.ref == 'refs/heads/ops/step4-pr340-qualification'))"
PUSH_GUARD = "github.repository == 'HMarcusWH/zeta-23-lean' && github.event_name == 'push' && github.ref == 'refs/heads/ops/step4-pr340-qualification'"
EVENTS = """on:
  pull_request:
    branches: [main]
    types: [opened, reopened, synchronize, edited]
  push:
    branches: [ops/step4-pr340-qualification]

"""
PUSH_EVENTS = """on:
  push:
    branches: [ops/step4-pr340-qualification]

"""
CONCURRENCY = {
    "canonical": ("  group: step4-canonical-${{ github.event_name == 'push' && github.ref || github.event.pull_request.head.sha }}\n",
                  "  group: pr340-inherited-canonical-${{ github.event_name == 'push' && github.ref || github.event.pull_request.head.sha }}\n"),
    "alternate": ("  group: step4-alternate-${{ github.event_name == 'push' && github.ref || github.event.pull_request.head.sha }}\n",
                  "  group: pr340-inherited-alternate-${{ github.event_name == 'push' && github.ref || github.event.pull_request.head.sha }}\n"),
    "orchestrate": ("  group: step4-successor-v2-${{ github.event.pull_request.head.sha || github.sha }}\n",
                    "  group: pr340-inherited-contracts-${{ github.event.pull_request.head.sha || github.sha }}\n"),
}
ORIGINAL_SUPPLEMENTAL = '''          if test "$GITHUB_EVENT_NAME" = pull_request && test "$PR_ACTION" = synchronize &&
              test -f "$root/ROUND3_ACTIVE_SCOPES.json"; then
            python3 -B "$root/supplemental_execution.py" matrix --head "$SOURCE_SHA" \\
              --previous-head "$PREVIOUS_HEAD" --out "$matrix"
          fi
'''
SUPPLEMENTAL_REPLACEMENT = '''          python3 -B verification/step4-pr340/route_research.py supplemental \\
            --repo . --head "$SOURCE_SHA" --out "$matrix"
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source_path(key):
    require(key in KEYS, "Unknown inherited workflow")
    return ".github/workflows/step4-pr333-" + key + ".yml"


def target_path(key):
    require(key in KEYS, "Unknown inherited workflow")
    return ".github/workflows/step4-pr340-inherited-" + key + ".yml"


def field(block, name):
    pattern = re.compile(r"^    " + re.escape(name) + r":([^\n]*)\n(?:^(?: {6,}[^\n]*|)[\n])*", re.MULTILINE)
    matches = list(pattern.finditer(block))
    require(len(matches) <= 1, "Repeated job field: " + name)
    return matches[0] if matches else None


def scalar(match):
    text = match.group(0).split(":", 1)[1].strip()
    if text.startswith((">", "|")):
        text = " ".join(text.splitlines()[1:]).strip()
    text = re.sub(r"\s+", " ", text)
    if text.startswith("${{") and text.endswith("}}"):
        text = text[3:-2].strip()
    return text


def route_job(key, name, block):
    needs = field(block, "needs")
    if needs:
        previous = scalar(needs)
        require(re.fullmatch(r"\[?[A-Za-z0-9_, -]+\]?", previous) is not None,
                "Unexpected inherited dependency syntax")
        dependencies = [x.strip() for x in previous.strip("[]").split(",")]
        require(AUTH_JOB not in dependencies, "Inherited workflow is already routed")
        replacement = "    needs: [" + ", ".join([AUTH_JOB, *dependencies]) + "]\n"
        block = block[:needs.start()] + replacement + block[needs.end():]
    else:
        line = block.index("\n") + 1
        block = block[:line] + "    needs: " + AUTH_JOB + "\n" + block[line:]
    gate = field(block, "if")
    if name in ROOT_GATES[key]:
        expected = TWO_EVENT_GATE if key in {"alternate", "canonical"} else SIMPLE_GATE
        require(gate is not None and scalar(gate) == expected,
                "Inherited root route preimage differs")
        expression = "needs." + AUTH_JOB + ".result == 'success'"
    elif gate:
        expression = "needs." + AUTH_JOB + ".result == 'success' && (" + scalar(gate) + ")"
    else:
        return block
    replacement = "    if: ${{ " + expression + " }}\n"
    return block[:gate.start()] + replacement + block[gate.end():]


def authorization_job(key):
    guard = PUSH_GUARD if key == "orchestrate" else EVENT_GUARD
    return f'''  {AUTH_JOB}:
    if: >-
      {guard}
    runs-on: ubuntu-22.04
    timeout-minutes: 30
    permissions:
      contents: read
    env:
      ROUTED_HEAD: ${{{{ github.event.pull_request.head.sha || github.sha }}}}
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          ref: ${{{{ env.ROUTED_HEAD }}}}
          fetch-depth: 0
          persist-credentials: false
      - uses: actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065
        with:
          python-version: '3.13'
      - name: Authenticate full combined source and the exact inherited execution route
        run: python3 -B verification/step4-pr340/route_research.py check --repo . --head "$ROUTED_HEAD" --workflow {key} --out "$RUNNER_TEMP/route.json"
      - uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        with:
          name: pr340-inherited-route-{key}-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}
          path: ${{{{ runner.temp }}}}/route.json
          if-no-files-found: error

'''


def render(key, original):
    require(key in KEYS, "Unknown inherited workflow")
    text = original.decode("utf-8")
    require(text.startswith("name: ") and text.count("\njobs:\n") == 1,
            "Inherited workflow document shape differs")
    text = "name: Step 4 research inherited " + key + "\n" + text.split("\n", 1)[1]
    starts = list(re.finditer(r"^on:\n", text, re.MULTILINE))
    require(len(starts) == 1, "Inherited event block differs")
    start = starts[0].start()
    end = text.index("permissions:\n", start)
    require(end > start and text[end - 1] == "\n", "Inherited permissions boundary differs")
    text = text[:start] + (PUSH_EVENTS if key == "orchestrate" else EVENTS) + text[end:]
    if key in CONCURRENCY:
        before, after = CONCURRENCY[key]
        require(text.count(before) == 1, "Inherited concurrency preimage differs")
        text = text.replace(before, after)
    if key == "r2-composition":
        require(text.count(ORIGINAL_SUPPLEMENTAL) == 1,
                "Inherited supplemental activation preimage differs; review the final repaired adapter explicitly")
        text = text.replace(ORIGINAL_SUPPLEMENTAL, SUPPLEMENTAL_REPLACEMENT)
    header, jobs = text.split("jobs:\n", 1)
    matches = list(re.finditer(r"^  ([a-z0-9_-]+):\n", jobs, re.MULTILINE))
    require(matches and matches[0].start() == 0 and not any(m[1] == AUTH_JOB for m in matches),
            "Inherited job inventory differs")
    require(ROOT_GATES[key] <= {m[1] for m in matches}, "An inherited root route disappeared")
    parts = []
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(jobs)
        parts.append(route_job(key, match[1], jobs[match.start():end]))
    return (header + "jobs:\n" + authorization_job(key) + "".join(parts)).encode("utf-8")


def event_authority(environment, payload, head):
    require(environment.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong workflow repository")
    event = environment.get("GITHUB_EVENT_NAME")
    if event == "pull_request":
        pr = payload.get("pull_request", {})
        require(payload.get("number") == 340 and pr.get("number") == 340
                and payload.get("action") in {"opened", "reopened", "synchronize", "edited"}
                and pr.get("head", {}).get("repo", {}).get("full_name") == REPOSITORY
                and pr.get("base", {}).get("repo", {}).get("full_name") == REPOSITORY
                and pr.get("head", {}).get("ref") == RESEARCH_BRANCH
                and pr.get("base", {}).get("ref") == "main"
                and pr.get("head", {}).get("sha") == head,
                "Wrong research pull request source, target or action")
    elif event == "push":
        require(environment.get("GITHUB_REF") == STAGING_REF
                and environment.get("GITHUB_SHA") == head and payload.get("after") == head
                and payload.get("ref") == STAGING_REF and payload.get("deleted") is False
                and payload.get("repository", {}).get("full_name") == REPOSITORY,
                "Wrong qualification staging ref or source")
    else:
        raise ValueError("Unsupported research execution event")
    return event


def source_authority(repo, head):
    sys.path.insert(0, str(repo))
    from research.RHRC.integration.documentation_combined import merge_all_scope, step4_research_composition_scope
    report = merge_all_scope.validate_descendant(repo, require_clean=True)
    epoch = report.get("composition_source_epoch")
    if epoch == "RHRC_STEP4_RESEARCH_COMPOSITION_V2":
        from research.RHRC.integration.documentation_combined import step4_research_composition_v2_scope
        repaired = step4_research_composition_v2_scope.REPAIRED_HEAD
    else:
        repaired = step4_research_composition_scope.REPAIRED_HEAD
    validate_source_report(report, head, repaired, epoch=epoch)
    return report


def validate_source_report(report, head, repaired, *, epoch="RHRC_STEP4_RESEARCH_COMPOSITION_V1"):
    require(isinstance(repaired, str) and re.fullmatch(r"[0-9a-f]{40}", repaired)
            and repaired not in {"0" * 40, research.BASE, research.RESEARCH}
            and report["checked_commit"] == head
            and report["schema"] == "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1"
            and report["status"] == "PASS_SOURCE_SCOPE_ONLY"
            and isinstance(epoch, str) and epoch in research.COMPOSITION_POLICIES
            and report.get("composition_source_epoch") == epoch
            and report["composition_research"] == research.RESEARCH
            and report["composition_repaired"] == repaired
            and re.fullmatch(r"[0-9a-f]{40}", report["checked_tree"])
            and re.fullmatch(r"[0-9a-f]{40}", report["composition_authored"])
            and re.fullmatch(r"[0-9a-f]{64}", report["path_policy"])
            and report["path_policy"] != "0" * 64
            and report["canonical_product_count"] == 77
            and report["preserved_matching_registered_shards"] == 16
            and all(report.get(key) is False for key in
                    ("proof_acceptance", "step4_proof_acceptance", "current_compiler_accepted",
                     "canonical_admission", "independent_approval"))
            and all(report.get(key) == "OPEN" for key in ("RH", "C1", "Step4")),
            "Inherited execution lacks complete current composition authority")
    if epoch == "RHRC_STEP4_RESEARCH_COMPOSITION_V2":
        require(report.get("composition_predecessor") == research.PREVIOUS_COMPOSITION
                and report.get("composition_predecessor_path_policy") == research.PREVIOUS_COMPOSITION_POLICY
                and isinstance(report.get("composition_seal_commit"), str)
                and re.fullmatch(r"[0-9a-f]{40}", report["composition_seal_commit"])
                and report["composition_seal_commit"] != "0" * 40,
                "Inherited V2 execution lost prior composition authority or a separate seal")


def full_selection(campaign, selected):
    require(isinstance(selected, list) and len(selected) == len(set(selected)) == 59
            and len(campaign["routes"]) == len(campaign["digests"]) == 59
            and set(selected) == set(campaign["routes"]) == set(campaign["digests"])
            and campaign["root_count"] == 174,
            "Inherited campaign omits registered scopes or changes its 59/174 census")


def authenticate_copies(repo, report):
    repaired, head = report["composition_repaired"], report["checked_commit"]
    results = {}
    for key in KEYS:
        source, target = source_path(key), target_path(key)
        before = research.git(repo, "show", repaired + ":" + source)
        require(before == (repo / source).read_bytes() == research.git(repo, "show", head + ":" + source),
                "Original inherited workflow changed: " + key)
        after = (repo / target).read_bytes()
        require(after == render(key, before) == research.git(repo, "show", head + ":" + target),
                "Inherited workflow is not its exact reviewed routing postimage: " + key)
        results[key] = {"source": source, "source_blob": research.blob(before),
                        "target": target, "target_blob": research.blob(after),
                        "target_sha256": sha256(after).hexdigest()}
    return results


def check(repo, head, key):
    require(key in KEYS, "Unknown inherited workflow")
    payload = research.read(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    event = event_authority(os.environ, payload, head)
    require(key != "orchestrate" or event == "push",
            "The inherited contract copy is restricted to qualification staging pushes")
    report = source_authority(repo, head)
    routes = authenticate_copies(repo, report)
    version = "V2" if report["composition_source_epoch"] == "RHRC_STEP4_RESEARCH_COMPOSITION_V2" else "V1"
    return {"schema": "PR340_INHERITED_WORKFLOW_ROUTE_" + version, "head": head, "tree": report["checked_tree"],
            "path_policy": report["path_policy"], "composition_authored": report["composition_authored"],
            "composition_source_epoch": report["composition_source_epoch"],
            "repaired": report["composition_repaired"], "event": event, "workflow": key,
            "reviewed_routes": routes, "status": "PASS_SOURCE_AND_EXECUTION_ROUTE_ONLY",
            "proof_acceptance": False, "canonical_admission": False, "independent_approval": False,
            "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"}


def supplemental(repo, head):
    report = source_authority(repo, head)
    authenticate_copies(repo, report)
    directory = repo / "verification/step4-pr333/r3-integration-20261210"
    sys.path.insert(0, str(directory))
    # Reuse only the census derivation, whose implementation and all underlying
    # registries are inherited byte-for-byte from authenticated R. Its PR333
    # previous-head and canonical-child authorizer is deliberately not called.
    spec = importlib.util.spec_from_file_location("pr340_inherited_supplemental_census", directory / "supplemental_execution.py")
    census = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(census)
    original, campaign = census.frozen, census.full_campaign(repo)
    scopes, digests = campaign["routes"], campaign["digests"]
    require(len(scopes) == len(digests) == 59 and campaign["root_count"] == 174
            and scopes.keys() == digests.keys(), "Complete inherited supplemental census differs")
    marker = original.ACTIVATION.relative_to(repo).as_posix()
    raw = (repo / marker).read_bytes()
    require(raw == research.git(repo, "show", report["composition_repaired"] + ":" + marker)
            == research.git(repo, "show", head + ":" + marker), "Inherited full campaign marker changed")
    record = research.read(raw)
    predecessor = record["reviewed_predecessor"]
    research.git(repo, "merge-base", "--is-ancestor", predecessor, report["composition_repaired"])
    selected = original.activation_scopes(record, scopes, predecessor,
        schema=original.MIXED_ACTIVATION_SCHEMA, digest=original.MIXED_REGISTRY_DIGESTS)
    full_selection(campaign, selected)
    return {"registry_sha256": original.MIXED_REGISTRY_DIGESTS,
            "registry_sha256_by_scope": {name: digests[name] for name in selected},
            "scopes": selected, "campaign": original.MIXED_CAMPAIGN,
            "execution_routes": {name: scopes[name] for name in selected},
            "activation": {"schema": "PR340_COMPOSED_INHERITED_FULL_CAMPAIGN_" +
                           ("V2" if report["composition_source_epoch"] == "RHRC_STEP4_RESEARCH_COMPOSITION_V2" else "V1"),
                           "head": head, "composition_source_epoch": report["composition_source_epoch"],
                           "tree": report["checked_tree"], "path_policy": report["path_policy"],
                           "composition_authored": report["composition_authored"],
                           "repaired": report["composition_repaired"],
                           "marker": marker, "marker_sha256": sha256(raw).hexdigest(),
                           "marker_reviewed_predecessor": predecessor,
                           "scope_count": 59, "root_count": 174,
                           "activation_kind": "FRESH_PROOFS_AT_AUTHENTICATED_COMBINED_HEAD",
                           "campaign": original.MIXED_CAMPAIGN, "proof_acceptance": False,
                           "prior_proof_receipts_reused": False},
            "proof_acceptance": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("render", "check", "supplemental"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--head")
    parser.add_argument("--workflow", choices=KEYS)
    parser.add_argument("--repaired")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.resolve()
    require(not output.exists() and output != repo and repo not in output.parents,
            "Routing evidence must be new and outside source")
    if args.mode == "render":
        sys.path.insert(0, str(repo))
        from research.RHRC.integration.documentation_combined import step4_repair_scope, step4_repair_scope_v2
        require(args.repaired is not None, "Missing repaired parent")
        ancestry = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), "merge-base",
                                   "--is-ancestor", step4_repair_scope_v2.BASE, args.repaired],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(ancestry.returncode in (0, 1), "Cannot authenticate repaired workflow source ancestry")
        scope = step4_repair_scope_v2 if ancestry.returncode == 0 and args.repaired != step4_repair_scope_v2.BASE \
            else step4_repair_scope
        parent = scope.inspect(repo, args.repaired)
        require(parent["checked_commit"] == args.repaired and parent["proof_acceptance"] is False,
                "Unqualified repaired source identity")
        output.mkdir(parents=True)
        for key in KEYS:
            raw = research.git(repo, "show", args.repaired + ":" + source_path(key))
            target = output / target_path(key)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(render(key, raw))
        return
    require(args.head is not None and re.fullmatch(r"[0-9a-f]{40}", args.head), "Missing exact current head")
    result = check(repo, args.head, args.workflow) if args.mode == "check" else supplemental(repo, args.head)
    output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
