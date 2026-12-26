"""Rejection controls on invented bundles. These fixtures are not proof evidence."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summarize as s

HARNESS = sorted(s.HARNESSES)[0]
ENTRY = {"run_id": 11, "attempt": 1}
SRC = "a" * 64


def seal(route, files):
    """Reproduce the harness seal so that content checks are reached."""
    files.pop("SHA256SUMS", None)
    summary = json.loads(files.pop("summary.json"))
    log = "tensor/tensor-comparator.log" if route == "tensor" else "kernel/comparator.log"
    files["SHA256SUMS"] = "".join(f"{s.digest(d)}  {n}\n" for n, d in sorted(files.items())).encode()
    summary.update(evidence_sha256=s.digest(files["SHA256SUMS"]), comparator_sha256=s.digest(files[log]))
    files["summary.json"] = json.dumps(summary).encode()
    return files


def bundle(route):
    module, theorem = s.ROUTES[route]
    common = dict(tree=s.TREE, run_id="11", module=module, theorem=theorem, mathlib="m", exports={"x": 1})
    kernels = ["Lean paranoid", "nanoda", "Lean default"] if route == "tensor" else ["nanoda", "Lean default"]
    log = "".join(f"Running {k} kernel on solution\n{k} kernel accepts the solution\n" for k in kernels)
    log = (log + "Your solution is okay!\n").encode()
    common["comparator_log_sha256"] = s.digest(log)
    files = {"inputs.txt": "\n".join([s.SOURCE, s.TREE, HARNESS, "11", "1", route, module, theorem]).encode()}
    if route == "tensor":
        controls = json.dumps(dict(accepted="clean", rejected=["wrong-statement", "extra-axiom", "tampered"])).encode()
        files.update({"tensor/controls.json": controls, "tensor/tensor-comparator.log": log,
                      "tensor/receipt.json": json.dumps(dict(
                          common, commit=s.SOURCE, attempt="1", harness_sha=HARNESS, verdict="PASS",
                          statement="_root_.RiemannHypothesis", controls_sha256=s.digest(controls),
                          accepted_by=["Lean default", "Lean paranoid", "nanoda"],
                          root=dict(axioms={theorem: s.AXIOMS}),
                          tools=dict(judge=dict(sha256=dict(nanoda_bin="n"))))).encode()})
    else:
        logs = ["build.log", route + "-axioms.log", route + "-fresh.log"]
        files.update({name: name.encode() for name in logs})
        files.update({"kernel/comparator.log": log, "kernel/receipt.json": json.dumps(dict(
            common, head=s.SOURCE, run_attempt="1", statement="RiemannHypothesis", source_sha256=SRC,
            nanoda_accepted=True, lean_kernel_accepted=True, wrapper="w", olean_sha256="o",
            axioms={theorem: s.AXIOMS, "w": s.AXIOMS}, tools=dict(nanoda_bin="n"))).encode(),
            route + "-lean.json": json.dumps(dict(
                head=s.SOURCE, tree=s.TREE, module=module, theorem=theorem, type="RiemannHypothesis",
                axioms=s.AXIOMS, source_sha256=SRC, olean_sha256="o",
                commands=[dict(log=n, exit_code=0, sha256=s.digest(n.encode())) for n in logs])).encode()})
    files["summary.json"] = json.dumps(dict(
        route=route, source_commit=s.SOURCE, source_tree=s.TREE, source=s.source_path(route), source_sha256=SRC,
        module=module, theorem=theorem, statement="RiemannHypothesis", axioms=s.AXIOMS, harness_sha=HARNESS,
        run="11", attempt="1", lean="PASS", nanoda="PASS", mathlib="m", exports={"x": 1},
        nanoda_sha256="n")).encode()
    return seal(route, files)


def edit(files, name, **changes):
    record = json.loads(files[name])
    record.update(changes)
    files[name] = json.dumps(record).encode()


class Controls(unittest.TestCase):
    def reject(self, route, files, message):
        with self.assertRaisesRegex(ValueError, message):
            s.check_evidence(route, ENTRY, HARNESS, files, SRC)

    def test_accepts_every_complete_route(self):
        for route in s.ROUTES:
            with self.subTest(route):
                s.check_evidence(route, ENTRY, HARNESS, bundle(route), SRC)

    def test_rejects_changed_missing_and_extra_files(self):
        for route in ("strict", "tensor"):
            log = "kernel/comparator.log" if route == "strict" else "tensor/tensor-comparator.log"
            for change in (lambda f: f.update({log: f[log] + b" "}), lambda f: f.pop(log),
                           lambda f: f.update(extra=b"")):
                files = bundle(route)
                change(files)
                self.reject(route, files, "differ from SHA256SUMS")

    def test_rejects_resealed_kernel_failures(self):
        for route, receipt, log in (("strict", "kernel/receipt.json", "kernel/comparator.log"),
                                    ("tensor", "tensor/receipt.json", "tensor/tensor-comparator.log")):
            files = bundle(route)
            files[log] = files[log].replace(b"nanoda kernel accepts", b"nanoda kernel rejected")
            edit(files, receipt, comparator_log_sha256=s.digest(files[log]))
            self.reject(route, seal(route, files), "no acceptance by nanoda")

    def test_rejects_resealed_receipts(self):
        for route, name, changes in (
                ("strict", "kernel/receipt.json", dict(nanoda_accepted=False)),
                ("strict", "kernel/receipt.json", dict(axioms={})),
                ("strict", "strict-lean.json", dict(axioms=s.AXIOMS + ["sorryAx"])),
                ("strict", "strict-lean.json", dict(commands=[])),
                ("tensor", "tensor/receipt.json", dict(verdict="FAIL")),
                ("tensor", "tensor/receipt.json", dict(accepted_by=["nanoda"])),
                ("tensor", "tensor/controls.json", dict(rejected=[]))):
            with self.subTest(route=route, changes=changes):
                files = bundle(route)
                edit(files, name, **changes)
                self.reject(route, seal(route, files), route)

    def test_rejects_wrong_identity(self):
        self.reject("compact_windows", bundle("strict"), "unexpected route")
        for args in ((dict(ENTRY, run_id=12), HARNESS, SRC), (ENTRY, "other", SRC), (ENTRY, HARNESS, "b" * 64)):
            with self.assertRaises(ValueError):
                s.check_evidence("strict", args[0], args[1], bundle("strict"), args[2])

    def test_selection_needs_all_six(self):
        full = {r: ENTRY for r in s.ROUTES}
        s.check_selection(full)
        for wrong in ({k: v for k, v in full.items() if k != "tensor"}, dict(full, other=ENTRY),
                      dict(full, strict=dict(ENTRY, run_id=0)), dict(full, strict={"run_id": 1})):
            with self.assertRaises(ValueError):
                s.check_selection(wrong)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            json.loads('{"strict":1,"strict":2}', object_pairs_hook=s.unique_keys)

    def test_job_must_succeed(self):
        run = dict(id=11, path=s.WORKFLOW, event="push", head_sha=HARNESS)
        job = dict(name="strict · Lean + Nanoda", status="completed", conclusion="success", run_attempt=1,
                   head_sha=HARNESS, steps=[dict(name=s.SEAL_STEP, conclusion="success")])
        s.check_job("strict", ENTRY, run, [job])
        bad = [(run, [dict(job, conclusion=c)]) for c in ("failure", "cancelled", "skipped", None)]
        bad += [(run, []), (run, [job, copy.deepcopy(job)]), (dict(run, head_sha="x"), [job]),
                (dict(run, path="x"), [job]), (run, [dict(job, steps=[])])]
        for r, jobs in bad:
            with self.assertRaises(ValueError):
                s.check_job("strict", ENTRY, r, jobs)


if __name__ == "__main__":
    unittest.main()
