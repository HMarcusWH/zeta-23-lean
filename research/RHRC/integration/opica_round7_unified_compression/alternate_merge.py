"""Merge only independently verified alternate groups, with explicit gaps."""
import argparse
from pathlib import Path
from .common import load,require,write,safe_output,sha
from .transport import verify,seal,verify_first_generation,seal_first_generation,verify_recursive,bind_recursive,FIRST_GENERATION

def merge(inputs,products,out):
    out=safe_output(out);verify(products);epoch=load(products/"EPOCH_MANIFEST.json")
    ids=sorted(p["id"] for p in load(products/"CAMPAIGN_RESULTS.json"));seen=set();keys=set()
    records=[];rejected=[];generations=[];sources=[];stops=[];attempted=initial=0
    for folder in sorted(inputs.iterdir()) if inputs.is_dir() else []:
        path=folder/"r7-alternate" if (folder/"r7-alternate").is_dir() else folder
        try:
            verify_first_generation(path);a=load(path/"ALTERNATE_RESULTS.json");g=a["group"]
            require(a.get("schema")=="OPICA_R7_ALTERNATE_RESULTS_V1" and a.get("RH")=="OPEN"
                    and type(g)is int and 0<=g<6 and g not in seen and a["epoch"]==epoch,"alternate group identity mismatch")
            assigned={t for i,t in enumerate(ids) if i%6==g}
            require(set(a["assigned_targets"])==assigned,"alternate group denominator mismatch")
            local={(r["target"],r["candidate"]) for r in a["results"]}
            require(len(local)==len(a["results"]) and not keys&local and {r["target"] for r in a["results"]}<=assigned,"duplicate or escaped alternate result")
            seen.add(g);keys|=local;records.extend(a["results"]);rejected.extend(a.get("rejected_executions",[]))
            source={"group":g,"manifest":sha(path/FIRST_GENERATION),"generation_status":"BLOCKED"}
            sub=path/"generations"
            try:
                r=verify_recursive(path)
                require(r["epoch"]==epoch,"recursive group epoch differs")
                generations.extend(r["records"]);stops.append(r["stopping_reason"]);attempted+=r["attempted"];initial+=r["initial_qualified_providers"]
                source.update({"generation_status":"RECEIVED","generation_manifest":sha(sub/"TRANSPORT_MANIFEST.json")})
            except (ValueError,OSError,KeyError,TypeError) as exc:
                stops.append("BLOCKED_RECURSIVE_GROUP");rejected.append({"group":g,"stage":"recursive","reason":str(exc)[:1200]})
            sources.append(source)
        except (ValueError,OSError,KeyError,TypeError) as exc:rejected.append({"artifact":folder.name,"reason":str(exc)[:1200]})
    missing=sorted(set(range(6))-seen)
    if missing:rejected.append({"missing_alternate_groups":missing})
    write(out/"ALTERNATE_RESULTS.json",{"schema":"OPICA_R7_ALTERNATE_RESULTS_V1","results":records,"rejected_executions":rejected,
        "epoch":epoch,"source_groups":sources,"RH":"OPEN"})
    sub=out/"generations";sub.mkdir()
    write(sub/"RECURSIVE_GENERATIONS.json",{"schema":"OPICA_R7_RECURSIVE_GENERATIONS_V1","epoch":epoch,
        "records":generations,"attempted":attempted,"initial_qualified_providers":initial,
        "stopping_reason":"PARTIAL_OR_BLOCKED_GENERATIONS" if missing or any(s not in {"BOUNDED_GENERATIONS","NO_QUALIFIED_PROVIDERS"} for s in stops) else "BOUNDED_GENERATIONS",
        "source_groups":sources,"RH":"OPEN"})
    seal_first_generation(out)
    seal(sub);bind_recursive(out);seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("inputs","products","out"):a.add_argument(n,type=Path)
    x=a.parse_args();merge(x.inputs,x.products,x.out)
