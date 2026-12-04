"""Source and pinned compiler dependency checks for the exact optional M51 handoff."""

import argparse
from collections import deque
import json
from pathlib import Path
import re
import subprocess

ARCHIVED_GWIN = "6b2e219f8984022e64e4c7126b36cc64a80ae158:verification/step4-pr333/expected/GammaSuccessorExpected.lean"
POLAR_EXPECTED = "HEAD:verification/step4-pr333/expected/M51PolarExpected.lean"
SCOPE = "continuation-m51-m50-handoff-attributed"
HANDOFF = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean"
EXPECTED = "Step4PR333Expected/M51M50HandoffExpected.lean"
OLD = ("Zeta23/Step4Compression/Analytic/GWIN/GammaWindow.lean",
       "Zeta23/Step4Compression/Analytic/GWIN/OriginalGammaTails.lean")
MOMENT = "Zeta23Arithmetic/New/Endgame/OneSidedCriterion.lean"


def git(*args):
    return subprocess.check_output(["git", *args])


def source(stage, receipt):
    expected = r"(?m)^def GWIN06 : Prop :=\n(?:(?:  +).*\n)+"
    old = git("show", ARCHIVED_GWIN).decode()
    new = git("show", POLAR_EXPECTED).decode()
    if re.search(expected, old)[0] != re.search(expected, new)[0]:
        raise ValueError("M51 polar fixture changed frozen GWIN.06")
    prepared = json.loads((receipt / "successor-inputs.json").read_text())
    if prepared["scope"] != SCOPE or prepared["head"] != git("rev-parse", "HEAD").decode().strip():
        raise ValueError("M51 proof-value check is running on the wrong exact scope")
    queue = deque([HANDOFF, EXPECTED])
    visited = set()
    while queue:
        path = queue.popleft()
        if path in visited:
            continue
        if path in OLD:
            raise ValueError(f"Legacy Gamma window source leaked into narrow handoff: {path}")
        text = (stage / path).read_text()
        visited.add(path)
        for spec in re.findall(r"^(?:(?:public|private) )?import\s+([^\n]+)", text, re.M):
            for module in spec.split("--", 1)[0].split():
                if re.fullmatch(r"(?:Zeta23(?:Arithmetic|WindowArithmetic)?|Step4PR333Expected)\.[\w.]+", module):
                    queue.append(module.replace(".", "/") + ".lean")
    if MOMENT not in visited:
        raise ValueError("M51 handoff lost the actual retained polar moments source")
    (receipt / "m51-cut-source.json").write_text(json.dumps({
        "head": prepared["head"], "tree": prepared["tree"], "scope": SCOPE,
        "project_import_files": len(visited), "gwin06_exact": True,
        "historical_gamma_modules_reached": [], "proof_authority": False,
    }, sort_keys=True, indent=2) + "\n")


SUPPORT = 'import Lean\n\nopen Lean\n\nnamespace M51ProofValueCut\n\n/-- Follow constants appearing in declaration types and proof values, including opaque values. -/\npartial def checkClosure (env : Environment) (forbidden : NameSet)\n    (visited : NameSet) (pending : List (Name × List Name)) : Except String NameSet := do\n  match pending with\n  | [] => return visited\n  | (current, ancestors) :: remaining =>\n    if forbidden.contains current then\n      throw s!"Forbidden proof-value dependency: {((current :: ancestors).reverse.map toString).intersperse " -> " |>.foldl (· ++ ·) ""}"\n    if visited.contains current then\n      checkClosure env forbidden visited remaining\n    else\n      let some decl := env.checked.get.find? current\n        | throw s!"Kernel environment lacks dependency {current}"\n      let children := decl.getUsedConstantsAsSet.toArray.toList.map fun dep =>\n        (dep, current :: ancestors)\n      checkClosure env forbidden (visited.insert current) (children ++ remaining)\n\ndef verify (env : Environment) (root : Name) (forbidden : NameSet)\n    (required : NameSet := {}) : Except String Nat := do\n  let some (.thmInfo _) := env.checked.get.find? root\n    | throw s!"The requested closure root is not a kernel theorem: {root}"\n  let reached ← checkClosure env forbidden {} [(root, [])]\n  for name in required.toArray do\n    if !reached.contains name then\n      throw s!"The requested retained moment declaration is missing from proof-value closure: {name}"\n  return reached.toArray.size\n\nend M51ProofValueCut\n'

IMPORTED = 'module\n\npublic section\n\ntheorem importedForbidden : True := True.intro\nopaque importedOpaque : True := importedForbidden\ntheorem importedIndirect : True := importedOpaque\ntheorem importedAllowed : True := True.intro\n'

CANARY = 'import ProofValueCut\nimport ProofValueCutImported\n\nopen Lean M51ProofValueCut\n\nrun_cmd do\n  let env ← getEnv\n  let blocked : NameSet := NameSet.ofList [`importedForbidden]\n  match verify env `importedIndirect blocked with\n  | .ok _ => throwError "Imported opaque proof dependency disappeared"\n  | .error error =>\n    unless error.contains "importedIndirect -> importedOpaque -> importedForbidden" do\n      throwError error\n  match verify env `importedAllowed blocked (NameSet.ofList [`True.intro]) with\n  | .error error => throwError error\n  | .ok count => logInfo m!"M51_PROOF_VALUE_CUT_IMPORTED_CANARY_PASS {count}"\n'

ACTUAL = 'import ProofValueCut\nimport Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff\n\nopen Lean M51ProofValueCut\n\nrun_cmd do\n  let env ← getEnv\n  let oldWindow := `IsPolar.exists_window_sub_mul_le\n  let some (.thmInfo _) := env.checked.get.find? oldWindow\n    | throwError "The old theorem is unavailable to the actual environment audit"\n  let blocked : NameSet := NameSet.ofList [\n    oldWindow, `Zeta23.Step4Compression.Analytic.GWIN.exists_window_sub_mul_le_gamma]\n  let moment := `IsPolar.eventually_moment_le\n  for (root, requirements) in [\n    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_signed_selector_candidate,\n       [moment, `Zeta23.Step4Compression.Analytic.GWIN.m51_original_signed_window]),\n    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_restricted_selector_candidate,\n       [moment, `Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_restricted_of_signed]),\n    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_schedule_candidate,\n       [moment, `Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_schedule_of_restricted,\n        `Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_selector_at_of_restricted])] do\n    match verify env root blocked (NameSet.ofList requirements) with\n    | .error error => throwError error\n    | .ok count => logInfo m!"M51_M50_PROOF_VALUE_CUT_PASS {root} {count}"\n'


def proof(stage, receipt):
    # This step runs after exact-type and axiom replay on the untouched source stage.
    # Audit-only files never participate in that materialization.
    output = stage / ".lake/build/lib/lean"
    output.mkdir(parents=True, exist_ok=True)
    for name, program in (("ProofValueCut", SUPPORT), ("ProofValueCutImported", IMPORTED),
                          ("ProofValueCutCanary", CANARY), ("M51M50CutCheck", ACTUAL)):
        path = stage / f"{name}.lean"
        if path.exists():
            raise ValueError(f"Unexpected pre-existing audit file: {path}")
        path.write_text(program)

    def check(name, compiled=False):
        command = ["lake", "env", "lean", "-j", "1", "--tstack=400000", "-DmaxHeartbeats=4000000"]
        if compiled:
            command += ["-o", str(output / f"{name}.olean")]
        command += [f"{name}.lean"]
        completed = subprocess.run(command, cwd=stage, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (receipt / f"{name}.log").write_text(completed.stdout)
        if completed.returncode:
            print(completed.stdout)
            raise ValueError(f"Lean proof-value check failed: {name}")
        return completed.stdout

    check("ProofValueCut", compiled=True)
    check("ProofValueCutImported", compiled=True)
    if check("ProofValueCutCanary").count("M51_PROOF_VALUE_CUT_IMPORTED_CANARY_PASS ") != 1:
        raise ValueError("The compiled-import proof-value checker canary did not pass")
    actual = check("M51M50CutCheck")
    if actual.count("M51_M50_PROOF_VALUE_CUT_PASS ") != 3:
        raise ValueError("The actual proof-value checker did not report all three roots")
    print(actual)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("source", "proof"))
    cli.add_argument("stage", type=Path)
    cli.add_argument("receipt", type=Path)
    options = cli.parse_args()
    (source if options.mode == "source" else proof)(options.stage.resolve(), options.receipt.resolve())
