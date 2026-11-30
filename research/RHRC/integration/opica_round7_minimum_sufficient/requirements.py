"""Typed contact discovery. Never turn a source resemblance into a transport theorem."""
from __future__ import annotations
import argparse
from pathlib import Path
from .policy import read,targets,OPEN,policy_digest
from .compiler import check_graph
from ..opica_round7_unified_compression.common import HERE as BASE,load,write,require,digest,canonical,safe_output,sha,identity
from ..opica_round7_unified_compression.transport import verify
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import seal

def discover(shared,out,corpus):
    epoch=check_graph(shared);out=safe_output(out)
    verify(corpus);ci=load(corpus/"MSM_CORPUS.json");source_map=load(corpus/"MSM_HISTORICAL_MAPPING.json")
    require(ci["complete"] is True and all(ci[k]==epoch[k] for k in ("head","tree","run","attempt","policy_sha256"))
            and ci["source_mapping_sha256"]==sha(corpus/"MSM_HISTORICAL_MAPPING.json"),"required historical corpus unavailable or epoch differs")
    require(source_map["manifest_sha256"]==ci["manifest_sha256"] and all(source_map[k]==epoch[k] for k in ("head","tree","run","attempt","policy_sha256")),"source mapping epoch differs")
    g=Graph(shared/"graph.sqlite",existing=True)
    by={r["id"]:r for r in load(BASE/"TARGETS.json")["targets"]}
    by.update({r["id"]:r for r in targets()})
    records=[];links=[]
    try:
        for template in read("INTERFACE_TEMPLATES.json")["templates"]:
            require(len(template["targets"])<=template["max_instances"]<=4,"template denominator")
            for tid in template["targets"]:
                t=by.get(tid)
                if t is None:
                    records.append({"template":template["template_id"],"target":tid,"status":"SOURCE_MAPPING_REQUIRED"});continue
                s=g.target_statement(t["root"],t.get("kind","type"))
                records.append({"template":template["template_id"],"target":tid,"root":t["root"],
                    "type":s,"type_sha256":s["type_sha256"] if s else None,
                    "obligations":template["prerequisite_proofs"],"guard":template["telescope_guard"],
                    "controls":template["controls"],"status":"TYPED_CONTACT_ONLY" if s else "SOURCE_MAPPING_REQUIRED",
                    "authority":"NO_IMPLICATION_OR_SUPPLIER_PROVED"})
        for lead in read("HISTORICAL_LEADS.json")["leads"]:
            matches=[]
            for path in lead.get("paths",[]):
                mod=path.removesuffix(".lean").replace("/",".")
                for name,kind,complete in g.db.execute("SELECT name,kind,complete FROM node WHERE module=? ORDER BY name",(mod,)):
                    if kind!="THEOREM" or not complete:continue
                    s=g.statement(name)
                    if s:matches.append({"name":name,"module":mod,"type_sha256":s["type_sha256"]})
            locators=[r for r in source_map["records"] if r["lead"]==lead["id"]]
            target=by.get(lead["target"])
            statement=g.target_statement(target["root"],target.get("kind","type")) if target else None
            status=("SOURCE_MAPPING_REQUIRED" if not locators else
                    "OPEN_NEW_TARGET_REQUIRED" if not statement else "SOURCE_BOUND_FROZEN_TARGET")
            links.append({**lead,"actual_typed_contacts":matches,"source_locators":locators,
                          "frozen_target":target,"target_type_sha256":statement["type_sha256"] if statement else None,
                          "status":status,"authority":"NO_HISTORICAL_EQUIVALENCE"})
    finally:g.db.close()
    require(len(records)<=40,"template contact cap exceeded")
    dag=[{"id":t["id"],"parents":t["prerequisites"],"root":t["root"],"calibration":t.get("calibration",False)} for t in targets()]
    write(out/"MSM_MINIMAL_SUFFICIENT_INTERFACES.json",{"schema":"OPICA_MSM_TYPED_CONTACTS_V1","epoch":epoch,"records":records,
          "obligation_dag":dag,"corpus_manifest_sha256":ci["manifest_sha256"],
          "source_mapping_sha256":ci["source_mapping_sha256"],
          "status":"SOURCE_BOUND_DISCOVERY_CONTACTS_NOT_THEOREM_AUTHORITY","claims":OPEN})
    with (out/"MSM_SOURCE_CROSSWALK.jsonl").open("xb") as f:
        for r in links:f.write(canonical(r))
    write(out/"MSM_HISTORICAL_CONTACTS.json",{"epoch":epoch,"records":links,
          "corpus_manifest_sha256":ci["manifest_sha256"],"source_mapping_sha256":ci["source_mapping_sha256"],"claims":OPEN})
    seal(out)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("shared",type=Path);p.add_argument("out",type=Path);p.add_argument("--corpus",type=Path,required=True);x=p.parse_args();discover(x.shared,x.out,x.corpus)
