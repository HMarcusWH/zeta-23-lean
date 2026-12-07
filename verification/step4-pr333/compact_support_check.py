"""Authenticate and independently check the remaining frozen compact support rows."""
import argparse
from collections import defaultdict
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import replay_successor as replay
from closure_successor import AXIOMS, CHANNELS, outputs, sha256
from compact_support_eligibility import SCOPES, selection
from compact_support_origins import PROJECT, cone_digest, import_cone, read_module, parse_module
from m36_policy import require

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO))

BASE = "1b31dbd9cbc15cd484cdc75b68dc3de06398a6c8"
TREE = "a8280f9b3a71a3e5cd9101a17a96a74b3a7c25fb"
POLICY = "06088264168eb1d1bf537f568d9915481b539d821a762ccd3d826462f375cc56"
HISTORICAL_BASE = "cfd066f1d2a9d926d04dae073f32bed2796d10b0"
HISTORICAL_MANIFEST_BLOB = "362ce9a90909a91403ecf542e10741c4fcce65bd"
REVIEWED_DELTA = [".github/workflows/step4-pr333-m24-m25-repair.yml",".github/workflows/step4-pr333-orchestrate.yml","Zeta23/Step4Compression/Native/S5/SlowOrderSchedule.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M22DefectCompletionCandidate.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M24FillingPreimage.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M24LiteralDataPreimage.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M24NormalizedPreimage.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M25AggregateComposition.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CommonCompletion.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralJoin.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWordDefs.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCoreDefs.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationPrice.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualMetric.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralHalf.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M47CovarianceReceipt.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M55CountBudget.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TwoSidedHandoff.lean","Zeta23Arithmetic/Research/Step4Compression/S34Slack/RebaseReceivers.lean","Zeta23Arithmetic/Research/Step4Compression/S34Slack/WindowReceivers.lean","Zeta23Arithmetic/Research/Step4Compression/S4Q/ActualHeight.lean","research/RHRC/graph/FILE_CLASSES.json","research/RHRC/integration/documentation_combined/STEP4_SUCCESSOR_SCOPE.json","research/RHRC/integration/documentation_combined/step4_scope.py","verification/step4-pr333/expected/ContinuationM25Expected.lean","verification/step4-pr333/expected/M34ActualArchiveExpected.lean","verification/step4-pr333/expected/M42ActualTraceExpected.lean","verification/step4-pr333/expected/M47DirectS3Expected.lean","verification/step4-pr333/expected/M49FixedHeightExpected.lean","verification/step4-pr333/expected/RebaseExpected.lean","verification/step4-pr333/replay_successor.py","verification/step4-pr333/test_replay_checks.py"]
FIXED_REGISTERS = {"CONTRACTS.json":"35e3a76164f898cb8fac8183827d52e953d46e92",
                   "CANDIDATES.json":"b03f0b74e7a2903e7cf2f03b680c3244828e7fe7"}
PREFIX = "verification/step4-pr333/"
HARNESS = {PREFIX + path for path in (
    "COMPACT_SUPPORT_ROOTS.json", "compact_support_eligibility.py", "compact_support_origins.py",
    "compact_support_check.py", "replay_successor.py", "closure_successor.py", "Step4Closure.lean",
)} | {".github/workflows/step4-compact-support-qualification.yml"}
OLD_BOUNDS = {
    ("Zeta23Arithmetic.New.ArithmeticOnly","star_inequality"),
    ("Zeta23Arithmetic.New.ArithmeticOnly","eventually_primeError_le_rpow"),
    ("Zeta23Arithmetic.NativePrincipal","weighted_upper_at"),
    ("Zeta23Arithmetic.NativePrincipal","principal_weighted_upper"),
    ("Zeta23Arithmetic.NativePrincipal","principal_fixed_strip"),
}
OLD_WINDOW = ("Zeta23Arithmetic.New.Endgame.OneSidedCriterion","exists_window_sub_mul_le")
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub
Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO), *args], text=True).strip()


def scope():
    name = os.environ["STEP4_REPLAY_SCOPE"]
    require(name in SCOPES, "unrecognized compact group")
    return name


def binding():
    from research.RHRC.integration.documentation_combined import step4_scope
    head = git("rev-parse","HEAD")
    require(head == os.environ["GITHUB_SHA"] and git("show","-s","--format=%P",head) == BASE,
            "diagnostic is not the sealed source's sole child")
    require(set(git("diff","--no-renames","--name-only",BASE,head).splitlines()) == HARNESS,
            "unexpected diagnostic changes")
    require(git("merge-base", HISTORICAL_BASE, BASE) == HISTORICAL_BASE,
            "historical compact source is not an ancestor")
    require(git("diff", "--name-only", "--no-renames", HISTORICAL_BASE, BASE).splitlines()
            == REVIEWED_DELTA, "unexpected change outside the reviewed compact rebind")
    seal = step4_scope.inspect(REPO,BASE)
    require(seal["checked_tree"] == TREE and seal["path_policy"] == POLICY
            and not seal["step4_proof_acceptance"], "sealed base differs")
    return {"source_head":BASE,"source_tree":TREE,"path_policy":POLICY,"diagnostic_head":head,
            "diagnostic_tree":git("rev-parse","HEAD^{tree}"),"run_id":os.environ["GITHUB_RUN_ID"],
            "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"job":os.environ["GITHUB_JOB"],"scope":scope()}


def records():
    name = scope()
    manifest_path = HERE/"COMPACT_SUPPORT_ROOTS.json"
    require(blob(manifest_path) == HISTORICAL_MANIFEST_BLOB,
            "the independent historical root inventory changed")
    manifest = read(manifest_path)
    require(set(manifest) == set(SCOPES),"wrong support group inventory")
    for f, want in FIXED_REGISTERS.items():
        require(replay.revision(BASE+":"+PREFIX+f) == want == replay.revision(replay.M39_HEAD+":"+PREFIX+f),
                "changed frozen register: "+f)
    contracts = replay.frozen_json(replay.M39_HEAD,"CONTRACTS.json")
    candidates = replay.frozen_json(replay.M39_HEAD,"CANDIDATES.json")
    selected = selection(candidates, contracts, name)
    rows = manifest[name]
    require(len(rows) == len(selected) and len({r["root"] for r in rows}) == len(rows),
            "duplicate or missing frozen support row")
    keyed = {r["root"]:r for r in selected}
    roles = {r["unit_id"]:r["role"] for r in contracts["units"]}
    for row in rows:
        original = keyed[row["root"]]
        require((row["unit"],row["file"],row["expected"],row["role"]) ==
                (original["unit_id"],original["file"],original["expected"],roles[original["unit_id"]]),
                "original compact proof row differs")
    return rows


def old_bytes(ref, path):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO),
                                    "show", f"{ref}:{path}"])


def historical_cone(stage, module, row):
    """Reconstruct the original independently pinned cone, using exact old bytes
    only for reviewed changed paths. Unchanged imported modules remain staged
    from the same authenticated compiler epoch."""
    found = {}
    todo = [module]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        path = name.replace(".", "/") + ".lean"
        if path == row["fixture"]:
            old = old_bytes(row["freeze"], replay.expected_repo_path(Path(path).stem))
            value, imports = parse_module(old, name)
        elif path in REVIEWED_DELTA:
            current = old_bytes(BASE, path)
            require((stage/path).read_bytes() == current,
                    "changed source is not the exact sealed source: "+path)
            value, imports = parse_module(old_bytes(HISTORICAL_BASE,path), name)
        else:
            value, imports = read_module(stage, name)
        found[name] = value
        todo.extend(imports)
    return found


def validate(stage,out):
    context = read(out/"successor-inputs.json")
    ident = read(out/"compact-support-source.json")
    name = scope()
    require((context["head"],context["tree"],context["epoch"],context["scope"],context["purpose"]) ==
            (ident["diagnostic_head"],ident["diagnostic_tree"],"compact",name,"stock"), "wrong replay identity")
    require(context["expected_source_freeze"] == replay.SLOW_ORDER_FREEZE and
            context["direct_elaboration_resources"]["arithmetic"] == ["--tstack=400000","-DmaxHeartbeats=4000000"],
            "expected source freeze or compact resources differ")
    require(read(out/"stage-inventory.json")==replay.tracked_inventory(stage), "compact stage changed")
    require((stage/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.35.0"
            and [r["rev"] for r in read(stage/"lake-manifest.json")["packages"] if r["name"]=="mathlib"]
            ==["56a005855ea17e0b0958f73ec801ae140b0a1679"], "wrong compiler or Mathlib")
    origins = {}
    rows = []
    for historical in records():
        row = dict(historical)
        src, fixture = row["file"], row["fixture"]
        require(row["source_blob"] == replay.revision(HISTORICAL_BASE+":"+src),
                "historical candidate changed "+src)
        source_blob = replay.revision(BASE+":"+src)
        require(blob(stage/src) == source_blob, "changed staged candidate "+src)
        fname=Path(fixture).stem
        expected_path=replay.expected_repo_path(fname)
        require(row["fixture_blob"] == replay.revision(row["freeze"]+":"+expected_path),
                "historical fixture changed "+fname)
        freeze=context["expected_type_sources"][fname]
        if freeze != row["freeze"]:
            require(fname == replay.REBASE_EXPECTED and freeze == replay.REBASE_EXPECTED_FREEZE,
                    "unexpected fixture successor "+fname)
        fixture_blob=replay.revision(freeze+":"+expected_path)
        require(blob(stage/fixture)==fixture_blob==replay.revision(BASE+":"+expected_path),
                "changed frozen fixture "+fname)
        module=replay.module(src)
        fixture_module=replay.module(fixture)
        old_cone=historical_cone(stage,module,historical)
        old_frozen=historical_cone(stage,fixture_module,historical)
        require(len(old_cone)==row["source_module_count"] and cone_digest(old_cone)==row["source_cone_sha256"]
                and len(old_frozen)==row["fixture_module_count"] and cone_digest(old_frozen)==row["fixture_cone_sha256"]
                and module not in old_frozen and row["fixture_imports_source_module"] is False,
                "original reviewed source or independent fixture cone changed "+row["root"])
        cone=import_cone(stage,module)
        frozen=import_cone(stage,fixture_module)
        require(module not in frozen, "current expected fixture imports the checked proof")
        for before, after in ((old_cone,cone),(old_frozen,frozen)):
            changed={m for m in set(before)&set(after) if before[m] != after[m]}
            require(all(m.replace(".", "/")+".lean" in REVIEWED_DELTA or
                        (m==fixture_module and freeze!=historical["freeze"]) for m in changed),
                    "unreviewed retained module changed "+row["root"])
        row.update(source_blob=source_blob, fixture_blob=fixture_blob, freeze=freeze,
                   source_module_count=len(cone), source_cone_sha256=cone_digest(cone),
                   fixture_module_count=len(frozen), fixture_cone_sha256=cone_digest(frozen),
                   historical_source_blob=historical["source_blob"],
                   historical_fixture_blob=historical["fixture_blob"],
                   historical_freeze=historical["freeze"],
                   historical_source_cone_sha256=historical["source_cone_sha256"],
                   historical_fixture_cone_sha256=historical["fixture_cone_sha256"])
        origins[row["root"]]=set(cone)
        rows.append(row)
    return rows,origins

def call(stage,cmd,log):
    with log.open("xb") as stream:
        result=subprocess.run(cmd,cwd=stage,stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode:
        with log.open("rb") as stream:
            stream.seek(max(0,log.stat().st_size-3600))
            print(stream.read().decode(errors="replace"), flush=True)
    require(result.returncode==0,"failed "+log.name)


def lean_cmd(objects, *args):
    return ["lake","env","bash","-c",'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"',
            "compact-support",str(objects),*map(str,args)]


def root_status(records, stock):
    actual={r["root"]:r for r in stock["roots"]}
    require(len(actual)==len(records)==stock["scope_denominator"] and stock["definition_denominator"]==0
            and stock["rigid_expected_type"] and not stock["proof_authority"],"stock population differs")
    passed=[]
    for r in records:
        s=actual[r["root"]]
        require((s["unit"],s["expected_name"],s["expected_source_commit"],s["candidate_source_blob"]) ==
                (r["unit"],r["expected"],r["freeze"],r["source_blob"]),"changed stock outcome population")
        if s["expected_build"] and s["candidate_build"] and s["status"]=="STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL":
            passed.append(r)
    return passed


def graph_receipts(stage, rows, origins, out, objects):
    graph=out/"dependency-closure.jsonl"
    modules=sorted({replay.module(r["file"]) for r in rows})
    requests=sorted((r["root"],replay.module(r["file"])) for r in rows)
    imports=''.join(f"import {m}\n" for m in modules)
    pairs=',\n'.join(f'    (`{root}, `{module})' for root,module in requests)
    driver=out/"SupportClosure.lean"
    driver.write_text("import Step4Closure\nimport Mathlib.NumberTheory.LSeries.RiemannZeta\n"+imports+
        "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"+
        f"  Step4Closure.exportClosure #[\n{pairs}\n  ] {json.dumps(str(graph))} false true\n")
    call(stage,lean_cmd(objects,"lean","-j1",f"--root={out}",driver),out/"closure-export.log")
    allowed=set().union(*(origins[r["root"]] for r in rows))
    summary=outputs(graph,requests,additional_project_modules=allowed)
    save(out/"closure-union.json",summary)
    nodes={}
    with graph.open() as stream:
        for line in stream:
            row=json.loads(line)
            if "schema" in row:break
            nodes[row["name"]]=(row["module"],row["kind"],set().union(*(row[k] for k in CHANNELS)))
    blocked={}
    reports={}
    contracts=replay.frozen_json(replay.M39_HEAD,"CONTRACTS.json")
    disallowed={r["planned_root"] for r in contracts["units"] if r["role"] in {
        "OPEN_SUPPLIER_TARGET","OPEN_SOURCE_JOIN_TARGET","BLOCKED_REPLACEMENT","TERMINAL_CANDIDATE","CALIBRATION_PROOF"
    } and r.get("planned_root")}
    intake=replay.frozen_json(replay.M39_HEAD,"M24_M26_INTAKE.json")
    for row in rows:
        root=row["root"];todo=[root];seen=set();project=[];axioms=[];violations=[];retained_window=[]
        while todo:
            name=todo.pop()
            if name in seen:continue
            seen.add(name)
            origin,kind,deps=nodes[name];todo.extend(deps-seen)
            if kind=="AXIOM":axioms.append(name)
            if origin.split(".",1)[0] not in PROJECT:continue
            path=origin.replace(".","/")+".lean"
            project.append({"name":name,"module":origin,"kind":kind})
            if origin not in origins[root] or not replay.permitted_source(path,"compact","original",intake):
                violations.append(f"unapproved source {origin}: {name}")
            key=(origin,name.rsplit(".",1)[-1])
            if name in disallowed or key in OLD_BOUNDS:
                violations.append("archived upper, terminal or unqualified provider: "+name)
            if key==OLD_WINDOW:
                retained_window.append(name)
                if row["unit"].startswith("GWIN.") or row["unit"].endswith("::gamma"):
                    violations.append("gamma proof uses retained window: "+name)
        require(set(axioms)<=AXIOMS, "unapproved transitive axioms")
        reports[root]={"closure_union_sha256":summary["closure_sha256"],"reachable_declarations":len(seen),
            "membership_sha256":digest(sorted(seen)),"axioms":sorted(axioms),"project_declarations":sorted(project,key=lambda item:item["name"]),
            "retained_window_references":sorted(retained_window),"policy_violations":sorted(violations)}
        if violations:blocked[root]=violations
    return reports,blocked


def object_for(stage,path):
    return stage/".lake/build/lib/lean"/Path(path).with_suffix(".olean")


def alternate(stage,rows,out):
    out.mkdir()
    objects = out / "objects"
    objects.mkdir()
    require(rows,"empty alternate population")
    names=[f"compact_support_target_{i:03d}" for i in range(1,len(rows)+1)]
    fixtures=sorted({replay.module(r["fixture"]) for r in rows})
    modules=sorted({replay.module(r["file"]) for r in rows})
    wrappers={}
    for label,imports in (("Challenge",fixtures),("Solution",fixtures+modules)):
        module="CompactSupport"+label
        path=out/(module+".lean")
        body=''.join(f"import {name}\n" for name in imports)+"\n"
        for target,row in zip(names,rows,strict=True):
            proof="by sorry" if label=="Challenge" else "@"+row["root"]
            body+=f"theorem {target} : {row['expected']} := {proof}\n"
        path.write_text(body)
        call(stage,lean_cmd(objects,"lean","-j1",f"--root={out}","-o",objects/(module+".olean"),path),out/(label+".log"))
        export=out/(module+".ndjson")
        with export.open("xb") as dest,(out/(label+"-export.log")).open("xb") as err:
            proc=subprocess.run(lean_cmd(objects,"leanexport",module,"--",*names,*PRIMITIVES),cwd=stage,stdout=dest,stderr=err)
        require(proc.returncode==0 and export.stat().st_size>0,"export failed: "+module)
        wrappers[label]={"source":sha256(path),"object":sha256(objects/(module+".olean")),"export":sha256(export)}
    config=out/"comparator.json"
    save(config,{"challenge_module":"CompactSupportChallenge","solution_module":"CompactSupportSolution",
                 "theorem_names":names,"permitted_axioms":sorted(AXIOMS),"enable_nanoda":True})
    log=out/"comparator.log"
    call(stage,["lake","comparator","--config",str(config),
        "--challenge-from-export="+str(out/"CompactSupportChallenge.ndjson"),
        "--solution-from-export="+str(out/"CompactSupportSolution.ndjson")],log)
    lines=log.read_text(errors="replace").splitlines()
    for marker in ("Running nanoda kernel on solution","nanoda kernel accepts the solution",
                   "Running Lean default kernel on solution","Lean default kernel accepts the solution","Your solution is okay!"):
        require(marker in lines, "missing affirmative comparator evidence: "+marker)
    for path in out.glob("*.ndjson"):
        with path.open("rb") as source,gzip.open(str(path)+".gz","wb",compresslevel=2) as dest:
            shutil.copyfileobj(source,dest)
        path.unlink()
    return {"wrappers":wrappers,"comparator_sha256":sha256(log),"config_sha256":sha256(config),
            "targets":{r["root"]:n for r,n in zip(rows,names,strict=True)}}


def qualify(stage,out):
    identity = binding()
    require(identity == read(out/"compact-support-source.json"),"mixed run, attempt or source")
    rows,origins=validate(stage,out)
    stock=read(out/"replay.json");inputs=read(out/"successor-inputs.json")
    require(all(stock[k]==inputs[k] for k in ("epoch","purpose","scope","tree","head","expected_type_sources","direct_elaboration_resources")),
            "mixed stock receipt")
    candidates=root_status(rows,stock)
    work=out/"qualification";work.mkdir()
    save(work/"stock-dispositions.json", {r["unit"]:{"root":r["root"],"status":r["status"]}
         for r in stock["roots"]})
    if not candidates:
        save(work/"scope-summary.json",{"required":len(rows),"stock_passed":0,"alternate_passed":0,
                                         "qualified_units":[],"proof_authority":False})
        raise ValueError("no successful frozen stock candidates")
    inputs_to_bind = {out/"stage-inventory.json", out/"replay.json", out/"compact-support-source.json",
                      out/"successor-inputs.json", out/"lean-version.log", HERE/"Step4Closure.lean",
                      out/"checker-preflight/checker-tools.sha256"}
    for row in candidates:
        for key in ("file","fixture"):
            inputs_to_bind.add(object_for(stage,row[key]))
        inputs_to_bind.add(out/("check-"+row["root"]+".log"))
    pinned = {path:sha256(path) for path in inputs_to_bind}
    save(work/"input-digests.json",{str(path.relative_to(stage) if path.is_relative_to(stage)
         else path.relative_to(out) if path.is_relative_to(out) else path.name):want
         for path,want in pinned.items()})
    require((out/"checker-preflight/checker-preflight-pass.txt").read_text().strip()=="NATIVE_CHECKER_PREFLIGHT_PASS",
            "alternate checker canary is missing")
    require(read(out/"exporter-canary/controls.json")["transitive_mock_RH"]=="rejected",
            "exporter canary missing")
    canary=out/"exporter-canary"
    require((canary/"Step4Closure.olean").is_file(),"tested exporter object missing")
    # Lean resolves a project namespace from the first search-path directory
    # containing that namespace. Never expose the synthetic Zeta23Arithmetic
    # canary namespace to production closure export.
    objects=work/"production-exporter"
    objects.mkdir()
    for artifact in sorted(canary.glob("Step4Closure.olean*")):
        require(artifact.is_file() and not artifact.is_symlink(),
                "unexpected tested exporter artifact")
        target=objects/artifact.name
        shutil.copyfile(artifact,target)
        require(sha256(target)==sha256(artifact),"tested exporter copy differs")
        pinned[artifact]=sha256(artifact)
        pinned[target]=sha256(target)
    require((objects/"Step4Closure.olean").is_file() and
            not (objects/"Zeta23Arithmetic").exists(), "synthetic namespace entered production exporter")
    save(work/"exporter-isolation.json", {
        "canary":"exporter-canary", "production":"qualification/production-exporter",
        "objects":{p.name:sha256(p) for p in objects.iterdir()},
        "project_namespaces_present":False,
        "negative_control_preserved":True})
    save(work/"active-root-pins.json",rows)
    graphs = {}
    blocked = {}
    comparator_receipts = {}

    def inspect_group(batch, name):
        folder = work / name
        folder.mkdir()
        try:
            current, exclusions = graph_receipts(stage, batch, origins, folder, objects)
        except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
            save(folder / "failure.json", {"stage":"closure", "reason":str(error)})
            if len(batch) == 1:
                blocked[batch[0]["root"]] = [str(error)]
            else:
                split(batch, name)
            return
        graphs.update(current)
        blocked.update(exclusions)
        for row in batch:
            save(folder / (row["unit"].replace(":","_")+"-closure.json"), current[row["root"]])
        eligible = [r for r in batch if r["root"] not in exclusions]
        if eligible:
            inspect_alternate(eligible, folder)

    def split(batch, name):
        half = len(batch) // 2
        inspect_group(batch[:half], name+"-a")
        inspect_group(batch[half:], name+"-b")

    def inspect_alternate(batch, folder):
        try:
            result = alternate(stage, batch, folder/"nanoda")
        except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
            for export in (folder/"nanoda").glob("*.ndjson"):
                with export.open("rb") as source,gzip.open(str(export)+".gz","wb",compresslevel=2) as target:
                    shutil.copyfileobj(source,target)
                export.unlink()
            save(folder/"alternate-failure.json",{"stage":"alternate","reason":str(error)})
            if len(batch)==1:
                blocked[batch[0]["root"]] = [str(error)]
            else:
                half = len(batch)//2
                for suffix,subset in (("a",batch[:half]),("b",batch[half:])):
                    target=folder/("alternate-"+suffix)
                    target.mkdir()
                    inspect_alternate(subset,target)
            return
        evidence = folder/"alternate.json"
        save(evidence,result)
        for r in batch:
            comparator_receipts[r["root"]] = (result["targets"][r["root"]], evidence)

    inspect_group(candidates, "batch")
    eligible = [r for r in candidates if r["root"] in comparator_receipts]
    require(read(out/"stage-inventory.json") == replay.tracked_inventory(stage),"stage changed during qualification")
    require(all(path.exists() and sha256(path)==want for path,want in pinned.items()),
            "stock, compiler, source, or checker inputs changed during independent qualification")
    for row in eligible:
        root=row["root"];check=out/("check-"+root+".log")
        ax=replay.parse_axiom_report(root,check.read_text())
        require(ax is not None,"stock axiom report missing")
        result={**identity,**row,"proof_authority":False,"scope_result":"PINNED_STOCK_CLOSURE_AND_NANODA_PASS",
            "rigid_stock_log_sha256":sha256(check),"stock_axioms":sorted(ax),"stage_inventory_sha256":sha256(out/"stage-inventory.json"),
            "proof_module_object_sha256":sha256(object_for(stage,row["file"])),
            "expected_module_object_sha256":sha256(object_for(stage,row["fixture"])),
            "closure_membership_sha256":graphs[root]["membership_sha256"],"closure_sha256":graphs[root]["closure_union_sha256"],
            "alternate_target":comparator_receipts[root][0],"alternate_receipt_sha256":sha256(comparator_receipts[root][1]),
            "alternate_receipt":str(comparator_receipts[root][1].relative_to(out)),
            "compiler_version_sha256":sha256(out/"lean-version.log"),
            "checker_tools_sha256":sha256(out/"checker-preflight/checker-tools.sha256"),
            "extractor_sha256":sha256(HERE/"Step4Closure.lean"),"extractor_object_sha256":sha256(objects/"Step4Closure.olean")}
        save(work/(row["unit"].replace(":","_")+"-receipt.json"),result)
    save(work/"scope-summary.json",{"required":len(rows),"stock_passed":len(candidates),"alternate_passed":len(eligible),
         "qualified_units":[r["unit"] for r in eligible],"excluded":blocked,"proof_authority":False})
    require(len(eligible)==len(rows),"partial scope; inspect per-unit receipts")


def check_compiler_canary(stage, receipt):
    """Require the pinned exporter to inspect a transitive synthetic arithmetic proof."""
    out = receipt / "exporter-canary"
    (out / "Zeta23Arithmetic").mkdir(parents=True)
    exporter = REPO / "verification/step4-pr333/Step4Closure.lean"
    def compile_lean(path, label, root, object_path=None):
        command = ["lake", "env", "bash", "-c",
                   'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j1 "$@"',
                   "compact-support", str(out), f"--root={root}"]
        if object_path is not None:
            command.extend(["-o", str(object_path)])
        command.append(str(path))
        log = out / f"{label}.log"
        with log.open("xb") as stream:
            result = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        return result.returncode, log
    code, _ = compile_lean(exporter, "build-exporter", exporter.parent, out / "Step4Closure.olean")
    require(code == 0, "compact support pinned exporter did not compile")
    fixture = out / "Zeta23Arithmetic/QualificationProbe.lean"
    fixture.write_text(
        "import Init\n"
        "def RiemannHypothesis : Prop := ∀ n : Nat, n = n\n"
        "namespace Zeta23Arithmetic.QualificationProbe\n"
        "theorem oldRH : RiemannHypothesis := fun _ => rfl\n"
        "theorem good (n : Nat) : n.succ = n.succ := rfl\n"
        "theorem usesOldRH (n : Nat) : n.succ = n.succ := oldRH n.succ\n"
        "end Zeta23Arithmetic.QualificationProbe\n", encoding="utf-8")
    code, _ = compile_lean(fixture, "build-fixture", out, fixture.with_suffix(".olean"))
    require(code == 0, "compact support synthetic checker fixture did not compile")
    for name in ("good","usesOldRH"):
        driver = out / f"{name}.lean"
        graph = out / f"{name}.jsonl"
        driver.write_text(
            "import Step4Closure\nimport Zeta23Arithmetic.QualificationProbe\n"
            "set_option maxHeartbeats 0 in\nrun_cmd do\n"
            f"  Step4Closure.exportClosure #[(`Zeta23Arithmetic.QualificationProbe.{name}, "
            f"`Zeta23Arithmetic.QualificationProbe)] {json.dumps(str(graph))} false true\n",encoding="utf-8")
        code, log = compile_lean(driver, name, out)
        if name == "good":
            require(code == 0 and graph.is_file(), "compact support exporter rejected the positive control")
        else:
            require(code != 0 and "Unconditional project stock RH dependency Zeta23Arithmetic.QualificationProbe.oldRH"
                    in log.read_text(encoding="utf-8"), "compact support exporter missed the forbidden synthetic dependency")
    save(out / "controls.json", {"positive":"accepted", "transitive_mock_RH":"rejected",
                                "exporter_sha256":sha256(exporter),"proof_authority":False})


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=("identity","validate","canary","qualify"))
    cli.add_argument("stage",type=Path)
    cli.add_argument("receipt",type=Path)
    args=cli.parse_args()
    stage,out=args.stage.resolve(),args.receipt.resolve()
    if args.mode=="identity":
        out.mkdir(parents=True,exist_ok=True)
        save(out/"compact-support-source.json",binding())
    elif args.mode=="validate":
        rows,_=validate(stage,out)
        save(out/"compact-support-prepared.json",{"scope":scope(),"units":[r["unit"] for r in rows],
            "manifest_sha256":sha256(HERE/"COMPACT_SUPPORT_ROOTS.json"),
            "inputs_sha256":sha256(out/"successor-inputs.json"),"proof_authority":False})
    elif args.mode=="canary":
        check_compiler_canary(stage,out)
    else:
        qualify(stage,out)


if __name__=="__main__":
    main()
