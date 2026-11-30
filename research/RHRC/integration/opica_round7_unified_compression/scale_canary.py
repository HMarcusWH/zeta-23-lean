"""Actual retained arithmetic closure and Round4 support serialization canary."""
import argparse,zipfile,time,hashlib
from pathlib import Path
from .receipt_catalog_v2 import effective_catalog
from .common import HERE,load,require,sha,write,safe_output
from .supplier_costs import propagate
from ..opica_composition.canonical import canonical_bytes,load_bytes,ContractError
from .transport import seal

PRESSURE=("star_inequality","eventually_primeError_le_rpow","Data.integral_forms_long","Data.exists_family_covolumeSq_le",
"Data.heightPerRow_le","IsPolar.exists_window_sub_mul_le","entireL_ne_zero_of_primeError_le",
"Zeta23Arithmetic.Principal.weighted_upper_at","Zeta23Arithmetic.Principal.principal_weighted_upper")

def check(history,support,out):
    out=safe_output(out);t=time.monotonic()
    spec=next(r for r in effective_catalog()["artifacts"] if r["kind"]=="compact-common")
    path=history/(str(spec["id"])+".zip");require(sha(path)==spec["sha256"],"scale archive digest differs")
    import json
    with zipfile.ZipFile(path) as z,z.open("audit/Zeta23.RHReference.compact_literal_eventual_upper.edges.jsonl") as f:
        rows={r["name"]:r for r in map(json.loads,f)}
    require(len(rows)==208239,"historical scale denominator differs")
    adjacency={n:list(set(r["type_refs"]+r["value_refs"]+r["structural_refs"])) for n,r in rows.items()}
    require(all(d in adjacency for values in adjacency.values() for d in values),"historical scale boundary differs")
    def closure(seeds):
        seen=set(seeds);queue=list(seeds)
        while queue:
            for d in adjacency[queue.pop()]:
                if d not in seen:seen.add(d);queue.append(d)
        return seen
    measurements=[]
    for root in PRESSURE:
        start=time.monotonic();seeds=rows[root]["value_refs"];selected=sorted(seeds,key=lambda n:(n not in PRESSURE,n))[:4]
        measured=propagate(adjacency,seeds,selected,seconds=600)
        require(measured["status"]=="COMPLETE_SELECTED_MARGINALS","scale propagation incomplete")
        require(measured["union_count"]==len(closure(seeds)),"scale union differs")
        for r in measured["measured"]:
            direct=closure([r["name"]]);other=closure(set(seeds)-{r["name"]})
            require(r["closure_count"]==len(direct) and r["exclusive_among_all_direct_value_children"]==len(direct-other),"scale marginal differs")
        measurements.append({"root":root,"direct_count":len(seeds),"measurements":measured,"milliseconds":int((time.monotonic()-start)*1000)})
        write(out/("scale-"+str(len(measurements))+".json"),measurements[-1])
    del rows,adjacency
    # Raw V6 failure artifact: native report itself was within the old cap;
    # duplicating it inside the enclosing summary was not.
    with zipfile.ZipFile(support) as z:
        paths=[n for n in z.namelist() if "mathematics-native-" in n and n.endswith("/native/result.json")]
        require(len(paths)==1,"support fixture inventory differs")
        raw=z.read(paths[0]);native=load_bytes(raw)
    require(hashlib.sha256(raw).hexdigest()=="c995c55510f925d2e78031189eb341d2e314132bb062876235ff01e84c7ce957" and native["status"]=="PASS","support fixture drift")
    summary={"schema":"OPICA_MATHEMATICAL_SUPPORT_QUALIFICATION_V2","native_result_sha256":hashlib.sha256(raw).hexdigest(),
             "native_result_binding":{"path":"native/result.json","module_count":native["module_count"],"declaration_count":native["declaration_count"],
             "semantic_mutation_count":native["semantic_mutation_count"]}}
    require(load_bytes(canonical_bytes(summary))==summary,"reference-bound support report not portable")
    # Preserve the old per-record resource cap; do not globally raise it.
    try:canonical_bytes({"oversize":[0]*100001})
    except ContractError:pass
    else:raise ValueError("old structural bound was weakened")
    write(out/"SCALE_CANARY.json",{"status":"PASS_HISTORICAL_SCALE_AND_SUPPORT_SERIALIZATION_ONLY",
         "declarations":208239,"measurements":measurements,"support_summary":summary,"milliseconds":int((time.monotonic()-t)*1000),"RH":"OPEN"})
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("history","support","out"):a.add_argument(n,type=Path)
    x=a.parse_args();check(x.history,x.support,x.out)
