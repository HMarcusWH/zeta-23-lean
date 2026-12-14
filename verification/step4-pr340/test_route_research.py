"""DRAFT rejection controls for exact inherited workflow routes on the composition."""

import copy
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import qualify_research as research
import route_research as route

HEAD, TREE, REPAIRED, AUTHORED = "a" * 40, "b" * 40, "c" * 40, "d" * 40


def source_report():
    return {"checked_commit": HEAD, "checked_tree": TREE,
            "schema": "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1", "status": "PASS_SOURCE_SCOPE_ONLY",
            "composition_source_epoch": "RHRC_STEP4_RESEARCH_COMPOSITION_V1",
            "composition_research": research.RESEARCH, "composition_repaired": REPAIRED,
            "composition_authored": AUTHORED, "path_policy": "1" * 64,
            "canonical_product_count": 77, "preserved_matching_registered_shards": 16,
            "proof_acceptance": False, "step4_proof_acceptance": False,
            "current_compiler_accepted": False, "canonical_admission": False,
            "independent_approval": False, "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"}


def pull_request():
    return {"number": 340, "action": "synchronize", "pull_request": {
        "number": 340, "head": {"repo": {"full_name": route.REPOSITORY},
                                "ref": route.RESEARCH_BRANCH, "sha": HEAD},
        "base": {"repo": {"full_name": route.REPOSITORY}, "ref": "main"}}}


def stripped_jobs(text):
    jobs = text.split("\njobs:\n", 1)[1]
    matches = list(re.finditer(r"^  ([a-z0-9_-]+):\n", jobs, re.MULTILINE))
    output = {}
    for index, match in enumerate(matches):
        if match[1] == route.AUTH_JOB:
            continue
        end = matches[index + 1].start() if index + 1 < len(matches) else len(jobs)
        body = jobs[match.start():end]
        for field in ("needs", "if"):
            found = route.field(body, field)
            if found:
                body = body[:found.start()] + body[found.end():]
        output[match[1]] = body.strip()
    return output


class RouteControls(unittest.TestCase):
    def setUp(self):
        directory = research.HERE.parents[1] / ".github/workflows"
        if not directory.is_dir():
            directory = research.HERE.parent / "routing-templates"
        self.originals = {key: (directory / Path(route.source_path(key)).name).read_bytes() for key in route.KEYS}
        self.report = source_report()

    def test_exact_eight_additive_copies_preserve_all_other_job_bytes(self):
        self.assertEqual(len(route.KEYS), 8)
        for key, raw in self.originals.items():
            before = raw.decode()
            if key == "r2-composition":
                self.assertEqual(before.count(route.ORIGINAL_SUPPLEMENTAL), 1)
                before = before.replace(route.ORIGINAL_SUPPLEMENTAL, route.SUPPLEMENTAL_REPLACEMENT)
            after = route.render(key, raw).decode()
            self.assertEqual(stripped_jobs(before), stripped_jobs(after), key)
            self.assertIn(route.PUSH_EVENTS if key == "orchestrate" else route.EVENTS, after)
            self.assertIn(route.PUSH_GUARD if key == "orchestrate" else route.EVENT_GUARD, after)
            self.assertNotIn("  workflow_dispatch:", after)

    def test_copied_concurrency_names_are_disjoint_and_cancel_policy_is_preserved(self):
        for key, (before, after) in route.CONCURRENCY.items():
            text = route.render(key, self.originals[key]).decode()
            self.assertNotIn(before, text)
            self.assertEqual(text.count(after), 1)
            cancels = lambda value: re.findall(r"^  cancel-in-progress: (.*)$", value, re.MULTILINE)
            self.assertEqual(cancels(text), cancels(self.originals[key].decode()))
            for bad in (self.originals[key].replace(before.encode(), b"  group: changed\n"),
                        self.originals[key].replace(before.encode(), (before + before).encode())):
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "concurrency"):
                    route.render(key, bad)

    def test_contract_copy_is_push_only_while_original_main_pr_route_is_preserved(self):
        original = self.originals["orchestrate"].decode()
        self.assertIn("  pull_request:\n", original)
        self.assertIn("    branches: [main]\n", original)
        copied = route.render("orchestrate", self.originals["orchestrate"]).decode()
        self.assertNotIn("  pull_request:\n", copied)
        self.assertIn(route.PUSH_EVENTS, copied)
        for key in set(route.KEYS) - {"orchestrate"}:
            self.assertIn(route.EVENTS, route.render(key, self.originals[key]).decode())

    def test_every_original_job_requires_full_composition_authorization(self):
        for key, raw in self.originals.items():
            text = route.render(key, raw).decode().split("\njobs:\n", 1)[1]
            positions = list(re.finditer(r"^  ([a-z0-9_-]+):\n", text, re.MULTILINE))
            for index, job in enumerate(positions):
                if job[1] == route.AUTH_JOB:
                    continue
                end = positions[index + 1].start() if index + 1 < len(positions) else len(text)
                block = text[job.start():end]
                self.assertIn(route.AUTH_JOB, route.scalar(route.field(block, "needs")))
                gate = route.field(block, "if")
                if gate:
                    self.assertIn("needs." + route.AUTH_JOB + ".result == 'success'", route.scalar(gate))

    def test_unknown_root_route_or_changed_supplemental_preimage_rejects(self):
        for key in route.KEYS:
            raw = self.originals[key]
            if route.ROOT_GATES[key]:
                replacement = raw.replace(b"pull_request.number == 333", b"pull_request.number == 999")
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "preimage"):
                    route.render(key, replacement)
        raw = self.originals["r2-composition"].decode()
        for bad in (raw.replace(route.ORIGINAL_SUPPLEMENTAL, ""),
                    raw.replace(route.ORIGINAL_SUPPLEMENTAL, route.ORIGINAL_SUPPLEMENTAL * 2),
                    raw.replace("$root/supplemental_execution.py", "$root/supplemental.py")):
            with self.assertRaisesRegex(ValueError, "preimage"):
                route.render("r2-composition", bad.encode())
        with self.assertRaisesRegex(ValueError, "Unknown"):
            route.render("arbitrary", self.originals["paper"])

    def test_document_event_and_job_shapes_fail_closed(self):
        raw = self.originals["paper"]
        for bad in (raw.replace(b"on:\n", b"on:\non:\n", 1),
                    raw.replace(b"jobs:\n", b"jobs:\njobs:\n", 1),
                    b"# unexpected prefix\n" + raw,
                    raw.replace(b"  retained:\n", b"  missing-retained:\n", 1)):
            with self.assertRaises(ValueError):
                route.render("paper", bad)

    def test_exact_pr340_and_explicit_staging_push_are_supported(self):
        env = {"GITHUB_REPOSITORY": route.REPOSITORY, "GITHUB_EVENT_NAME": "pull_request"}
        self.assertEqual(route.event_authority(env, pull_request(), HEAD), "pull_request")
        push = {"after": HEAD, "ref": route.STAGING_REF, "deleted": False,
                "repository": {"full_name": route.REPOSITORY}}
        env.update(GITHUB_EVENT_NAME="push", GITHUB_REF=route.STAGING_REF, GITHUB_SHA=HEAD)
        self.assertEqual(route.event_authority(env, push, HEAD), "push")

    def test_other_pr_fork_branch_event_or_head_cannot_authorize_execution(self):
        env = {"GITHUB_REPOSITORY": route.REPOSITORY, "GITHUB_EVENT_NAME": "pull_request"}
        for field, value in (("number", 333), ("action", "labeled")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                route.event_authority(env, {**pull_request(), field: value}, HEAD)
        for section, field, value in (("head", "sha", "f" * 40), ("head", "ref", "other-branch"),
                                      ("base", "ref", "repair-branch"),
                                      ("head", "repo", {"full_name": "other/repo"}),
                                      ("base", "repo", {"full_name": "other/repo"})):
            payload = pull_request()
            payload["pull_request"][section][field] = value
            with self.subTest(section=section, field=field), self.assertRaises(ValueError):
                route.event_authority(env, payload, HEAD)
        for key, value in (("GITHUB_EVENT_NAME", "workflow_dispatch"),
                           ("GITHUB_EVENT_NAME", "schedule"), ("GITHUB_REPOSITORY", "other/repo")):
            with self.assertRaises(ValueError):
                route.event_authority({**env, key: value}, pull_request(), HEAD)

    def test_main_or_deleted_or_different_staging_push_rejects(self):
        env = {"GITHUB_REPOSITORY": route.REPOSITORY, "GITHUB_EVENT_NAME": "push",
               "GITHUB_REF": route.STAGING_REF, "GITHUB_SHA": HEAD}
        payload = {"ref": route.STAGING_REF, "after": HEAD, "deleted": False,
                   "repository": {"full_name": route.REPOSITORY}}
        for field, value in (("ref", "refs/heads/main"), ("after", "f" * 40), ("deleted", True),
                             ("repository", {"full_name": "other/repo"})):
            with self.subTest(field=field), self.assertRaises(ValueError):
                route.event_authority(env, {**payload, field: value}, HEAD)
        with self.assertRaises(ValueError):
            route.event_authority({**env, "GITHUB_REF": "refs/heads/main"}, payload, HEAD)

    def test_full_source_identity_and_all_scientific_holds_are_required(self):
        route.validate_source_report(self.report, HEAD, REPAIRED)
        changes = {"checked_commit": "f" * 40, "checked_tree": "unknown",
                   "schema": "RHRC_STEP4_LOCAL_SOURCE_V1", "status": "RUNNING",
                   "composition_source_epoch": "unknown", "composition_research": "f" * 40,
                   "composition_repaired": "f" * 40, "composition_authored": "unknown",
                   "path_policy": "0" * 64, "canonical_product_count": 76,
                   "preserved_matching_registered_shards": 15, "proof_acceptance": True,
                   "step4_proof_acceptance": True, "current_compiler_accepted": True,
                   "canonical_admission": True, "independent_approval": True,
                   "RH": "PROVED", "C1": "PROVED", "Step4": "PROVED"}
        for key, value in changes.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                route.validate_source_report({**self.report, key: value}, HEAD, REPAIRED)
        for predecessor in ("0" * 40, research.BASE, research.RESEARCH):
            with self.assertRaises(ValueError):
                route.validate_source_report({**self.report, "composition_repaired": predecessor}, HEAD, predecessor)

    def make_checkout(self, repo):
        committed = {}
        for key, raw in self.originals.items():
            for path, content in ((route.source_path(key), raw),
                                   (route.target_path(key), route.render(key, raw))):
                target = repo / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(content)
                committed[path] = content
        return committed

    def test_copies_are_exactly_derived_from_unchanged_repaired_parent_workflows(self):
        with tempfile.TemporaryDirectory() as work:
            repo = Path(work)
            committed = self.make_checkout(repo)
            with patch.object(research, "git", side_effect=lambda r, *cmd: committed[cmd[-1].split(":", 1)[1]]):
                rows = route.authenticate_copies(repo, self.report)
                self.assertEqual(set(rows), set(route.KEYS))
                self.assertTrue(all(rows[key]["source"] == route.source_path(key) for key in route.KEYS))

    def test_mutated_original_or_copy_or_proof_command_rejects(self):
        for mutation in ("original", "copy-name", "copy-command", "copy-gate"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as work:
                repo = Path(work)
                committed = self.make_checkout(repo)
                path = route.source_path("canonical") if mutation == "original" else route.target_path("canonical")
                content = (repo / path).read_bytes()
                if mutation == "copy-command":
                    content = content.replace(b"canonical_successor.py produce", b"canonical_successor.py skipped")
                elif mutation == "copy-gate":
                    content = content.replace(b"needs: composition-authorization", b"needs: unreviewed-authorization", 1)
                else:
                    content += b"\n# unauthorized change\n"
                (repo / path).write_bytes(content)
                with patch.object(research, "git", side_effect=lambda r, *cmd: committed[cmd[-1].split(":", 1)[1]]):
                    with self.assertRaises(ValueError):
                        route.authenticate_copies(repo, self.report)

    def test_full59_and174_are_mandatory_and_all44_is_insufficient(self):
        selected = ["scope-" + str(n) for n in range(59)]
        campaign = {"routes": dict.fromkeys(selected, "EXISTING_SUPPLEMENTAL_DRIVER"),
                    "digests": dict.fromkeys(selected, "1" * 64), "root_count": 174}
        route.full_selection(campaign, selected)
        for names in (selected[:44], selected[:15], selected[:-1], [*selected[:-1], selected[0]], selected + ["extra"]):
            with self.assertRaisesRegex(ValueError, "59/174"):
                route.full_selection(campaign, names)
        for key, value in (("root_count", 173), ("routes", dict(list(campaign["routes"].items())[:-1])),
                           ("digests", {})):
            with self.assertRaisesRegex(ValueError, "59/174"):
                route.full_selection({**campaign, key: value}, selected)


if __name__ == "__main__":
    unittest.main()
