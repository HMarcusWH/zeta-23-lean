"""Replay the actual pinned retrieval engines against a common frozen input.

This is a common-interface retrieval comparison, NOT reconstruction of a
historical compiler environment or an end-to-end historical campaign. Current
kernel qualification remains identical across engines and is recorded separately.
"""
from __future__ import annotations
from pathlib import Path
import hashlib,os,re,subprocess,sys,tarfile,tempfile
from .policy import OPEN
from ..opica_round7_unified_compression.common import REPO,git,load,write,sha,digest,require
from ..opica_round7_unified_compression.compiler_export import run
from ..opica_round7_unified_compression.resource_guard import remaining
from ..opica_composition.contracts import TargetSpec,SearchBudget
from ..opica_composition.proposals import validate_plan
from ..opica_composition.canonical import digest as plan_digest

COMPOSITION="research.RHRC.integration.opica_composition"
ROUND7="research.RHRC.integration.opica_round7_unified_compression"
PINS={
    "PINNED_HISTORICAL_OPICA":("2fe4a756e8576203cfb009314861616accdb6dde","4571fe6cc82466115beae5bea5037071ebec3524",COMPOSITION+".composition_search"),
    "V9":("e6cf01dc22f1eb93aa00176a295e0416160790c9","de2e98aa2916828f44827e3a470445b916265662",ROUND7+".retrieval"),
    "V10":("d52df865885364e4bf600a32db618e9f573df4b5","a109b1fd57d1d8d0d89712620071fc562061f66e",ROUND7+".retrieval"),
}
SCOPE="COMMON_CURRENT_TYPED_INPUT_AND_QUALIFICATION_NOT_HISTORICAL_END_TO_END"
CHILD=r'''
import importlib,json,resource,sys,time
from pathlib import Path
from types import SimpleNamespace
root=Path(sys.argv[1]).resolve();sys.path.insert(0,str(root))
package=sys.argv[2];module=sys.argv[3]
data=json.loads(Path(sys.argv[4]).read_text(encoding="utf-8"))
contracts=importlib.import_module(package+".contracts")
engine=importlib.import_module(module)
spec=contracts.TargetSpec.from_dict(data["target"])
budget=contracts.SearchBudget.from_dict(data["budget"])
grammar=contracts.GrammarProfile(sorted(spec.forbidden_constants),[])
start=time.monotonic_ns()
plans,complete,provenance=engine.retrieve(SimpleNamespace(statements=data["statements"]),spec,grammar,budget,data["expected_expression"])
elapsed=(time.monotonic_ns()-start)//1000000
imported={}
for n,m in sorted(sys.modules.items()):
    if n=="research" or n.startswith("research."):
        f=getattr(m,"__file__",None)
        if f:
            p=Path(f).resolve()
            if not p.is_relative_to(root):raise ValueError("unapproved historical import "+str(p))
            imported[n]=p.relative_to(root).as_posix()
out={"candidates":plans,"complete":complete,"provenance":provenance,
     "retrieval_elapsed_ms":elapsed,"retrieval_peak_rss_bytes":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024,
     "imported":imported}
Path(sys.argv[5]).write_text(json.dumps(out,sort_keys=True,allow_nan=False)+"\n",encoding="utf-8")
'''

def source_inventory(system):
    require(system in PINS,"unreviewed historical retrieval system")
    ref,tree,module=PINS[system]
    require(git("rev-parse",ref+"^{tree}").decode().strip()==tree,"historical source tree differs")
    inventory={}
    for entry in git("ls-tree","-r","-z",ref,"research/").split(b"\0"):
        if not entry:continue
        info,path=entry.decode("utf-8").split("\t",1);mode,kind,blob=info.split()
        if path.endswith(".py"):
            require(mode=="100644" or mode=="100755","nonregular historical Python source")
            require(kind=="blob" and re.fullmatch(r"[a-f0-9]{40}",blob),"historical source blob differs")
            inventory[path]=blob
    require(module.replace(".","/")+".py" in inventory,"pinned retrieval module unavailable")
    return {"system":system,"commit":ref,"tree":tree,"module":module,"files":inventory}

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def extract(system,root):
    inventory=source_inventory(system);root.mkdir()
    with tempfile.TemporaryFile() as f:
        subprocess.run(["git","-C",str(REPO),"--no-replace-objects","archive","--format=tar",inventory["commit"],*sorted(inventory["files"])],
                       stdout=f,check=True,timeout=120)
        f.seek(0)
        seen=set()
        with tarfile.open(fileobj=f,mode="r:") as archive:
            for m in archive:
                if m.isdir():continue
                require(m.isfile() and m.name in inventory["files"] and m.name not in seen,"unexpected historical archive member")
                src=archive.extractfile(m);data=src.read()
                require(git_blob(data)==inventory["files"][m.name],"historical archive blob mismatch")
                dest=root/m.name;require(dest.resolve().is_relative_to(root.resolve()),"historical archive path escape")
                dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);seen.add(m.name)
        require(seen==set(inventory["files"]),"historical archive denominator differs")
    return inventory

def request(plan,graph):
    f=plan["frozen"];inv=[]
    for c in f["constant_table"]:
        r=graph.statement(c["declaration"]);require(r and r["module"]==c["module"],"historical common donor absent")
        inv.append({"declaration":r["name"],"module":r["module"],"type_expression":r["type_expression"],"type_sha256":r["type_sha256"]})
    return {"freeze_sha256":plan["freeze_sha256"],"target":f["target"],"budget":f["budget"],
            "expected_expression":f["expected_expression"],"statements":inv}

def proposal(plan,raw,inventory):
    spec=TargetSpec.from_dict(plan["frozen"]["target"]);budget=SearchBudget.from_dict(plan["frozen"]["budget"])
    require(type(raw["complete"]) is bool and type(raw["candidates"]) is list and len(raw["candidates"])<=budget.candidates,
            "historical retrieval result denominator differs")
    require(raw["provenance"]["target_sha256"]==spec.expected_type_hash
            and raw["provenance"]["kernel_acceptance"] is False
            and raw["provenance"]["mathematical_exhaustiveness"] is False,"historical proposer overclaimed")
    require(raw["imported"].get(inventory["module"])==inventory["module"].replace(".","/")+".py"
            and all(p in inventory["files"] for p in raw["imported"].values()),"historical imports not pinned")
    for k in ("retrieval_elapsed_ms","retrieval_peak_rss_bytes"):
        require(type(raw[k]) is int and raw[k]>=0,"missing observed historical resource measurement")
    seen=set()
    for c in raw["candidates"]:
        validate_plan(c["term_plan"],budget)
        require(c["action_id"]==plan_digest(c["term_plan"],domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1")
                and c["action_id"] not in seen,"historical plan identity differs")
        seen.add(c["action_id"])
    return {**plan,"candidates":raw["candidates"],"bounded_menu_complete":raw["complete"],
            "provenance":{**raw["provenance"],"benchmark_engine":inventory["system"],"engine_commit":inventory["commit"],
                          "engine_tree":inventory["tree"],"source_inventory_sha256":digest(inventory),"comparison_scope":SCOPE},
            "kernel_qualification":"NOT_EXECUTED"}

class Adapter:
    def __init__(self,system):
        require(system in PINS,"unreviewed historical system");self.system=system
    def __call__(self,plan,graph,work):
        work.mkdir();req=request(plan,graph);write(work/"INPUT.json",req)
        with tempfile.TemporaryDirectory(prefix="msm-pinned-retrieval-") as temp:
            root=Path(temp)/"source";inventory=extract(self.system,root)
            write(work/"ENGINE_SOURCE.json",inventory)
            dest=work/"OUTPUT.json"
            timeout=remaining(req["budget"]["wall_seconds"]+60)
            require(timeout>0,"historical retrieval deadline")
            require(run(work,[sys.executable,"-I","-B","-c",CHILD,str(root),COMPOSITION,inventory["module"],
                        str(work/"INPUT.json"),str(dest)],work/"retrieval.log",timeout)==0,"historical retrieval subprocess failed")
            raw=load(dest)
        result=proposal(plan,raw,inventory)
        write(work/"REPLAY.json",{"scope":SCOPE,"input_sha256":sha(work/"INPUT.json"),"output_sha256":sha(dest),
              "inventory_sha256":digest(inventory),"proposal_sha256":digest(result),"claims":OPEN})
        return result

def verify_pair(folder,plan,graph,system):
    inventory=source_inventory(system);expected=request(plan,graph);proposals=[];resources=[]
    for lane in ("historical-producer","historical-independent"):
        w=folder/lane
        require(load(w/"ENGINE_SOURCE.json")==inventory and load(w/"INPUT.json")==expected,"historical retrieval input or source differs")
        raw=load(w/"OUTPUT.json");p=proposal(plan,raw,inventory)
        require(load(w/"REPLAY.json")=={"scope":SCOPE,"input_sha256":sha(w/"INPUT.json"),"output_sha256":sha(w/"OUTPUT.json"),
                "inventory_sha256":digest(inventory),"proposal_sha256":digest(p),"claims":OPEN},"historical retrieval receipt differs")
        proposals.append(p);resources.append({"elapsed_ms":raw["retrieval_elapsed_ms"],"peak_rss_bytes":raw["retrieval_peak_rss_bytes"]})
    require(proposals[0]==proposals[1],"independent historical retrieval differs")
    return proposals[0],resources
