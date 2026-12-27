"""Rejection controls on invented bundles. These fixtures are not proof evidence."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summary as s

HARNESS = "e" * 40
SOURCE = "c" * 40
TREE = "b" * 40
OBJECT = "f" * 64
CASES = [(r, p) for r in s.ROUTES for p in s.parts(r)]
SRC = "a" * 64


def seal(part, files):
    """Reproduce the harness seal so that content checks are reached."""
    files.pop("SHA256SUMS", None)
    summary = json.loads(files.pop("summary.json"))
    files["SHA256SUMS"] = "".join(f"{s.digest(d)}  {n}\n" for n, d in sorted(files.items())).encode()
    summary["evidence_sha256"] = s.digest(files["SHA256SUMS"])
    if part != "lean":
        log = "tensor/tensor-comparator.log" if part == "both" else "kernel/comparator.log"
        summary["comparator_sha256"] = s.digest(files[log])
    files["summary.json"] = json.dumps(summary).encode()
    return files


def bundle(route, part):
    module, theorem = s.ROUTES[route]
    common = dict(tree=TREE, run_id="11", module=module, theorem=theorem, mathlib="m", exports={"x": 1})
    kernels = ["Lean paranoid", "nanoda", "Lean default"] if route == "tensor" else ["nanoda", "Lean default"]
    log = "".join(f"Running {k} kernel on solution\n{k} kernel accepts the solution\n" for k in kernels)
    log = (log + "Your solution is okay!\n").encode()
    common["comparator_log_sha256"] = s.digest(log)
    files = {"inputs.txt": "\n".join([SOURCE, TREE, HARNESS, "11", "1", route, part, module, theorem]).encode()}
    if part == "both":
        controls = json.dumps(dict(accepted="clean", rejected=["wrong-statement", "extra-axiom", "tampered"])).encode()
        files.update({"tensor/controls.json": controls, "tensor/tensor-comparator.log": log,
                      "tensor/receipt.json": json.dumps(dict(
                          common, commit=SOURCE, attempt="1", harness_sha=HARNESS, verdict="PASS",
                          statement="_root_.RiemannHypothesis", controls_sha256=s.digest(controls),
                          accepted_by=["Lean default", "Lean paranoid", "nanoda"],
                          root=dict(axioms={theorem: s.AXIOMS}, source_sha256=SRC, module=module,
                                    olean_sha256=OBJECT, exit=0),
                          tools=dict(judge=dict(sha256=dict(nanoda_bin="n"))))).encode()})
    elif part == "nanoda":
        files.update({"build.log": b"b", "lean-commands.json": json.dumps(
            [dict(log="build.log", exit_code=0, sha256=s.digest(b"b"))]).encode(),
            "kernel/comparator.log": log, "kernel/receipt.json": json.dumps(dict(
                common, head=SOURCE, run_attempt="1", statement="RiemannHypothesis", source_sha256=SRC,
                nanoda_accepted=True, lean_kernel_accepted=True, wrapper="w", olean_sha256=OBJECT, compiler="v",
                axioms={theorem: s.AXIOMS, "w": s.AXIOMS}, tools=dict(nanoda_bin="n"))).encode()})
    else:
        logs = ["build.log", route + "-axioms.log", route + "-fresh.log"]
        files.update({name: name.encode() for name in logs})
        files[route + "-lean.json"] = json.dumps(dict(
            head=SOURCE, tree=TREE, module=module, theorem=theorem, type="RiemannHypothesis",
            axioms=s.AXIOMS, source_sha256=SRC, olean_sha256=OBJECT, lean="v",
            commands=[dict(log=n, exit_code=0, sha256=s.digest(n.encode())) for n in logs])).encode()
    summary = dict(
        route=route, part=part, source_commit=SOURCE, source_tree=TREE, source=s.source_path(route),
        source_sha256=SRC, module=module, theorem=theorem, statement="RiemannHypothesis", axioms=s.AXIOMS,
        harness_sha=HARNESS, run="11", attempt="1", olean_sha256=OBJECT, compiler="v")
    if part != "nanoda":
        summary["lean"] = "PASS"
    if part != "lean":
        summary.update(nanoda="PASS", mathlib="m", exports={"x": 1}, nanoda_sha256="n")
    files["summary.json"] = json.dumps(summary).encode()
    return seal(part, files)


def edit(files, name, **changes):
    record = json.loads(files[name])
    record.update(changes)
    files[name] = json.dumps(record).encode()


def verify(route, part, files, run=11, attempt=1, harness=HARNESS, source=None):
    return s.check_evidence(route, part, run, attempt, harness, files, source or SRC,
                            source_commit=SOURCE, source_tree=TREE)


class Controls(unittest.TestCase):
    def reject(self, route, part, files, message):
        with self.assertRaisesRegex(ValueError, message):
            verify(route, part, files)

    def test_accepts_every_complete_part(self):
        self.assertEqual(len(CASES), 11)
        for route in s.ROUTES:
            with self.subTest(route):
                s.combine(route, [verify(route, p, bundle(route, p)) for p in s.parts(route)])

    def test_rejects_changed_missing_and_extra_files(self):
        for part, log in (("lean", "build.log"), ("nanoda", "kernel/comparator.log"),
                          ("both", "tensor/tensor-comparator.log")):
            route = "tensor" if part == "both" else "strict"
            for change in (lambda f: f.update({log: f[log] + b" "}), lambda f: f.pop(log),
                           lambda f: f.update(extra=b"")):
                files = bundle(route, part)
                change(files)
                self.reject(route, part, files, "differ from SHA256SUMS")

    def test_rejects_resealed_kernel_failures(self):
        for route, part, folder, log in (("strict", "nanoda", "kernel/", "comparator.log"),
                                         ("tensor", "both", "tensor/", "tensor-comparator.log")):
            for kernel in ("nanoda", "Lean default"):
                files = bundle(route, part)
                name = folder + log
                files[name] = files[name].replace(kernel.encode() + b" kernel accepts",
                                                  kernel.encode() + b" kernel rejected")
                edit(files, folder + "receipt.json", comparator_log_sha256=s.digest(files[name]))
                self.reject(route, part, seal(part, files), "no acceptance by " + kernel)

    def test_rejects_resealed_receipts(self):
        for part, name, changes in (
                ("nanoda", "kernel/receipt.json", dict(nanoda_accepted=False)),
                ("nanoda", "kernel/receipt.json", dict(axioms={})),
                ("lean", "strict-lean.json", dict(axioms=s.AXIOMS + ["sorryAx"])),
                ("lean", "strict-lean.json", dict(commands=[])),
                ("both", "tensor/receipt.json", dict(verdict="FAIL")),
                ("both", "tensor/receipt.json", dict(accepted_by=["nanoda"])),
                ("both", "tensor/controls.json", dict(rejected=[]))):
            with self.subTest(part=part, changes=changes):
                route = "tensor" if part == "both" else "strict"
                files = bundle(route, part)
                edit(files, name, **changes)
                self.reject(route, part, seal(part, files), route)

    def test_rejects_wrong_identity(self):
        self.reject("compact_windows", "lean", bundle("strict", "lean"), "unexpected route")
        self.reject("strict", "nanoda", bundle("strict", "lean"), "unexpected part")
        for wrong in (dict(run=12), dict(attempt=2), dict(harness="other"), dict(source="b" * 64)):
            with self.assertRaises(ValueError):
                verify("strict", "lean", bundle("strict", "lean"), **wrong)

    def test_both_parts_are_required(self):
        found = [verify("strict", p, bundle("strict", p)) for p in ("lean", "nanoda")]
        for wrong in (found[:1], found[1:], [found[0]] * 2, [found[0], dict(found[1], compiler="other")]):
            with self.assertRaises(ValueError):
                s.combine("strict", wrong)

    def test_new_revision_and_wrong_binding(self):
        for head in ("6" * 40, "7" * 40):
            run = dict(id=19, path=s.WORKFLOW, event="workflow_dispatch", head_branch="main", head_sha=head)
            commit = dict(sha=head, tree=dict(sha=TREE))
            s.check_source(run, 19, head, TREE, commit)
            for change in (dict(id=20), dict(path="other"), dict(event="push"),
                           dict(head_sha=HARNESS), dict(head_branch="feature")):
                with self.assertRaisesRegex(ValueError, "wrong workflow run"):
                    s.check_source(dict(run, **change), 19, head, TREE, commit)
            for change in (dict(sha=HARNESS), dict(tree=dict(sha=SOURCE))):
                with self.assertRaisesRegex(ValueError, "source tree"):
                    s.check_source(run, 19, head, TREE, dict(commit, **change))

    def test_two_valid_but_different_objects_must_fail(self):
        lean = verify("strict", "lean", bundle("strict", "lean"))
        files = bundle("strict", "nanoda")
        for name in ("summary.json", "kernel/receipt.json"):
            edit(files, name, olean_sha256="0" * 64)
        nanoda = verify("strict", "nanoda", seal("nanoda", files))
        with self.assertRaisesRegex(ValueError, "olean_sha256"):
            s.combine("strict", [lean, nanoda])

    def test_tensor_object_must_match_root(self):
        files = bundle("tensor", "both")
        edit(files, "summary.json", olean_sha256="0" * 64)
        self.reject("tensor", "both", files, "olean_sha256")

    def test_job_must_succeed(self):
        run = dict(head_sha=HARNESS)
        job = dict(name="strict · lean", status="completed", conclusion="success", head_sha=HARNESS,
                   steps=[dict(name=s.SEAL_STEP, conclusion="success")])
        s.check_job("strict", "lean", run, [job])
        bad = [[dict(job, conclusion=c)] for c in ("failure", "cancelled", "skipped", None)]
        for jobs in bad + [[], [job, dict(job)], [dict(job, head_sha="x")], [dict(job, steps=[])]]:
            with self.assertRaises(ValueError):
                s.check_job("strict", "lean", run, jobs)

    def test_newest_artifact_is_selected(self):
        run = dict(id=11, run_attempt=2, head_sha=HARNESS)

        def item(attempt, **changes):
            return dict(dict(name=f"rh-six-strict-lean-{HARNESS[:8]}-11-{attempt}", expired=False,
                             workflow_run=dict(id=11, head_sha=HARNESS)), **changes)
        self.assertEqual(s.latest("strict", "lean", run, [item(1), item(2)])[0], 2)
        self.assertEqual(s.latest("strict", "lean", run, [item(1)])[0], 1)
        for wrong in ([], [item(1), item(1)], [item(3)], [item(1), item(2, expired=True)],
                      [item(1, workflow_run=dict(id=12, head_sha=HARNESS))]):
            with self.assertRaises(ValueError):
                s.latest("strict", "lean", run, wrong)

    def test_merge_opt_in_requires_exact_message_line_and_main(self):
        run = dict(id=19, path=s.WORKFLOW, event="push", head_branch="main", head_sha=SOURCE)
        commit = dict(sha=SOURCE, tree=dict(sha=TREE), message="Merge\n\n[verify-seven]")
        s.check_source(run, 19, SOURCE, TREE, commit, "seven")
        for r, c, mode in ((run, commit, "six"), (dict(run, head_branch="feature"), commit, "seven"),
                           (run, dict(commit, message="prefix [verify-seven]"), "seven"),
                           (dict(run, event="pull_request"), commit, "seven")):
            with self.assertRaisesRegex(ValueError, "wrong workflow run"):
                s.check_source(r, 19, SOURCE, TREE, c, mode)

    def test_seven_distinct_roots_and_twelve_parts(self):
        six = [s.combine(r, [verify(r, p, bundle(r, p)) for p in s.parts(r)]) for r in s.ROUTES]
        native = dict(route=s.NATIVE, theorem=s.NATIVE_TARGET, lean="PASS", nanoda="PASS",
                      parts=[dict(part="both")])
        seven = six + [native]
        s.check_inventory(six, "six")
        s.check_inventory(seven, "seven")
        self.assertEqual(sum(len(row["parts"]) for row in seven), 12)
        for incomplete in (six, six + [six[-1]], seven + [native],
                           six + [dict(native, theorem=s.ROUTES["tensor"][1])],
                           six + [dict(native, nanoda="FAIL")], six + [dict(native, parts=[])]):
            with self.assertRaises(ValueError):
                s.check_inventory(incomplete, "seven")

    def test_seven_does_not_consume_a_six_route_run(self):
        run = dict(id=11, run_attempt=2, head_sha=HARNESS)
        item = dict(name=f"rh-seven-native_tensor-both-{HARNESS[:8]}-11-2", expired=False,
                    workflow_run=dict(id=11, head_sha=HARNESS))
        self.assertEqual(s.latest(s.NATIVE, "both", run, [item], "seven"), (2, item))
        for bad in (dict(item, name=item["name"].replace("seven", "six")),
                    dict(item, workflow_run=dict(id=11, head_sha=SOURCE)), dict(item, expired=True)):
            with self.assertRaises(ValueError):
                s.latest(s.NATIVE, "both", run, [bad], "seven")


if __name__ == "__main__":
    unittest.main()
