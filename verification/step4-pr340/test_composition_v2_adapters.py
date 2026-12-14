"""Controls for the explicit V2 route; all V1 fixtures remain frozen."""

import copy
from hashlib import sha256
from pathlib import Path
import re
import unittest

import qualify_research as original
import qualify_research_v2 as native
import route_research_v2 as route
import aggregate_research_v2 as aggregate
import replay_research_v2 as replay

HEAD = "a" * 40
REPAIRED = "3dc1cc3f0bceb11f34ac222ca4088a6de350395b"


def report():
    return {"checked_commit": HEAD, "checked_tree": "b" * 40,
            "schema": "RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1",
            "status": "PASS_SOURCE_SCOPE_ONLY",
            "composition_source_epoch": "RHRC_STEP4_RESEARCH_COMPOSITION_V2",
            "composition_research": "da429f767bc4bad8d815f7aed2b85982ad15f237",
            "composition_original_research": "22f55b2e145b5b2c665d023a842163ef700ed67e",
            "composition_repaired": REPAIRED,
            "composition_authored": "c" * 40, "path_policy": "1" * 64,
            "canonical_product_count": 77, "preserved_matching_registered_shards": 16,
            "proof_acceptance": False, "step4_proof_acceptance": False,
            "current_compiler_accepted": False, "canonical_admission": False,
            "independent_approval": False, "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN"}


def pull(number, head, base):
    return {"number": number, "action": "synchronize", "pull_request": {
        "number": number, "head": {"repo": {"full_name": route.REPOSITORY},
                                   "ref": head, "sha": HEAD},
        "base": {"repo": {"full_name": route.REPOSITORY}, "ref": base}}}


def workers(text):
    jobs = text.split("\njobs:\n", 1)[1]
    positions = list(re.finditer(r"^  ([a-z0-9_-]+):\n", jobs, re.MULTILINE))
    result = {}
    for index, item in enumerate(positions):
        if item[1] == route.AUTH_JOB:
            continue
        end = positions[index + 1].start() if index + 1 < len(positions) else len(jobs)
        body = jobs[item.start():end]
        for field in ("needs", "if"):
            found = route.field(body, field)
            if found:
                body = body[:found.start()] + body[found.end():]
        result[item[1]] = body.strip()
    return result


class CompositionV2Controls(unittest.TestCase):
    def test_exact_parent_routes_and_same_owner(self):
        env = {"GITHUB_REPOSITORY": route.REPOSITORY, "GITHUB_EVENT_NAME": "pull_request"}
        cases = [(340, "research/step4-local-paths-20261212", "research/step4-closure-routes-20261201"),
                 (333, "research/step4-closure-routes-20261201", "main")]
        for args in cases:
            payload = pull(*args)
            self.assertEqual(route.event_authority(env, payload, HEAD), "pull_request")
            for change in ("number", "sha", "head", "base", "owner", "action"):
                bad = copy.deepcopy(payload)
                if change == "number": bad["number"] = 999
                elif change == "sha": bad["pull_request"]["head"]["sha"] = "0" * 40
                elif change in {"head", "base"}: bad["pull_request"][change]["ref"] = "unreviewed"
                elif change == "owner": bad["pull_request"]["head"]["repo"]["full_name"] = "fork/project"
                else: bad["action"] = "closed"
                with self.subTest(route=args, mutation=change), self.assertRaises(ValueError):
                    route.event_authority(env, bad, HEAD)
        with self.assertRaises(ValueError):
            route.event_authority(env, pull(340, cases[0][1], "main"), HEAD)

    def test_push_is_exact_staging_ref_and_head(self):
        env = {"GITHUB_REPOSITORY": route.REPOSITORY, "GITHUB_EVENT_NAME": "push",
               "GITHUB_REF": route.STAGING_REF, "GITHUB_SHA": HEAD}
        payload = {"ref": route.STAGING_REF, "after": HEAD, "deleted": False,
                   "repository": {"full_name": route.REPOSITORY}}
        self.assertEqual(route.event_authority(env, payload, HEAD), "push")
        for key, value in (("ref", "refs/heads/main"), ("after", "0" * 40), ("deleted", True)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                route.event_authority(env, {**payload, key: value}, HEAD)

    def test_old_epoch_changed_parent_missing_shards_and_admission_reject(self):
        value = report()
        route.validate_source_report(value, HEAD, REPAIRED)
        changes = {"composition_source_epoch": "RHRC_STEP4_RESEARCH_COMPOSITION_V1",
                   "composition_research": original.RESEARCH,
                   "composition_original_research": "0" * 40,
                   "composition_repaired": "600018f35a5da7b1c6d51570ea089be75bc88ec0",
                   "checked_commit": "0" * 40, "path_policy": "0" * 64,
                   "canonical_product_count": 76, "preserved_matching_registered_shards": 15,
                   "proof_acceptance": True, "current_compiler_accepted": True,
                   "canonical_admission": True, "independent_approval": True, "RH": "PROVED"}
        for key, changed in changes.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                route.validate_source_report({**value, key: changed}, HEAD, REPAIRED)

    def test_all_eight_workflows_preserve_worker_programs_and_bind_route(self):
        repo = Path(__file__).resolve().parents[2]
        self.assertEqual(len(route.KEYS), 8)
        for key in route.KEYS:
            before = (repo / route.source_path(key)).read_bytes()
            after = (repo / route.target_path(key)).read_bytes()
            self.assertEqual(after, route.render(key, before))
            expected = before.decode()
            if key == "r2-composition":
                self.assertEqual(expected.count(route.ORIGINAL_SUPPLEMENTAL), 1)
                expected = expected.replace(route.ORIGINAL_SUPPLEMENTAL, route.SUPPLEMENTAL_REPLACEMENT)
            self.assertEqual(workers(expected), workers(after.decode()), key)
            for block in after.decode().split("\njobs:\n", 1)[1].split("\n  ")[1:]:
                if re.match(r"[a-z0-9_-]+:\n", block) and not block.startswith(route.AUTH_JOB + ":"):
                    self.assertIn(route.AUTH_JOB, block)
            self.assertNotIn("  workflow_dispatch:", after.decode())
            self.assertIn(route.PUSH_EVENTS if key == "orchestrate" else route.EVENTS, after.decode())

    def test_frozen_original_49_types_and_186_contract_membership_unchanged(self):
        catalog = native.load_catalog()
        self.assertEqual(catalog, original.load_catalog())
        self.assertEqual(native.CATALOG_SHA256, "2599ce8564a3713efc16a50b7337cb64e1610bbb0332eaebfb3c81678da8440f")
        self.assertEqual(catalog["original_pr333_contract_units"], 186)
        self.assertEqual(len(catalog["rows"]), 49)
        self.assertEqual(len(native.PARTITIONS), 10)
        for module in catalog["modules"]:
            raw = (native.HERE / Path(module["fixture"]["path"]).name).read_bytes()
            native.authenticate_fixture(raw, module["fixture"])
            with self.assertRaises(ValueError):
                native.authenticate_fixture(raw + b"\n", module["fixture"])
        self.assertEqual(aggregate.native.SCHEMA, "PR340_NATIVE_RESEARCH_SCOPE_V2")
        self.assertEqual(aggregate.research.SCHEMA, "PR340_FINITE_RESEARCH_REPLAY_V2")
        self.assertEqual(len(replay.STUDIES), 19)
        self.assertEqual(sum(replay.GROUPS.values()), 54)

    def test_native_pair_is_only_versioned_adapter_and_artifact_renaming(self):
        root = Path(__file__).resolve().parents[2] / ".github/workflows"
        before = (root / "step4-pr340-native-pair.yml").read_text()
        expected = before.replace("name: Step 4 research native pair", "name: Step 4 composition V2 research native pair")
        expected = expected.replace("qualify_research", "qualify_research_v2").replace("pr340-native-", "composition-v2-native-")
        self.assertEqual((root / "step4-composition-v2-native-pair.yml").read_text(), expected)


if __name__ == "__main__":
    unittest.main()
