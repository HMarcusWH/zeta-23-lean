"""Research-state products derived only from authenticated run evidence."""
from .common import HERE,load,require,write,sha
from .transport import verify

def optional(path,default):
    return load(path) if path.is_file() else default

def general_receipt(general,epoch,products=None,executions=None,alternates=None,early_products=None,early_executions=None,early_alternates=None):
    gener={"schema":"OPICA_R8_GENERAL_GENERATIONS_V1","epoch":epoch,"registry":[],"waves":[],
        "stopping_reason":"NOT_RECEIVED","RH":"OPEN"}
    if general and (general/"PROVIDER_GENERATIONS.json").is_file():
        try:
            verify(general);r=load(general/"PROVIDER_GENERATIONS.json")
            require(r["epoch"]==epoch and r["RH"]=="OPEN","general generation source differs")
            from .provider_registry import verify_inventory
            from .dependency_graph import Graph
            for wave in r["waves"]:
                if not wave.get("epoch"):continue
                sub=general/f"generation-{wave['generation']:02d}/products"
                verify(sub);reg=load(sub/"PROVIDER_REGISTRY.json")["records"]
                g=Graph(sub/"graph.sqlite",existing=True)
                try:verify_inventory(g,wave["epoch"],reg)
                finally:g.db.close()
            if products is not None:
                from .generation_assurance import verify_generations
                r={**r,"independent_assurance":verify_generations(general,r,products,executions,alternates,
                                                                   early_products,early_executions,early_alternates)}
            gener=r
        except (ValueError,OSError,KeyError,TypeError) as exc:
            gener["stopping_reason"]="REJECTED_GENERATION_TRANSPORT"
            gener["reason"]=str(exc)[:1200]
            if (general/"PROVIDER_GENERATIONS.json").is_file():gener["raw_unreviewed_report_sha256"]=sha(general/"PROVIDER_GENERATIONS.json")
    return gener

def general_complete(gener):
    if gener.get("stopping_reason") not in {"NO_QUALIFIED_PROVIDERS","BOUNDED_GENERATIONS"} or gener.get("rejected") or gener.get("independent_assurance",{}).get("status")!="PASS_EXACT_GENERATION_RECONCILIATION" or gener.get("independent_assurance",{}).get("complete_population") is not True:
        return False
    if gener["stopping_reason"]=="NO_QUALIFIED_PROVIDERS":
        return not gener.get("registry") and not gener.get("waves")
    return bool(gener.get("waves")) and all(w.get("status")=="BOUNDED_PROVIDER_GENERATION_EXECUTED"
                    and not w.get("rejected") for w in gener["waves"])

def produce(products,out,epoch,qualified,summary,general=None,generation_receipt=None):
    costs=optional(products/"SUPPLIER_COSTS.json",{})
    write(out/"ARITHMETIC_PRESSURE_POINTS.json",{"epoch":epoch,"selected_costs":costs,
        "authority":"EXACT_MEASURED_DEPENDENCY_COSTS_NOT_NECESSITY","RH":"OPEN"})
    native=optional(products/"PREIMPORT_PROVENANCE.json",{})
    cross=optional(out/"PREIMPORT_CROSSWALK_SUMMARY.json",{})
    write(out/"NATIVE_SUFFICIENCY_MAP.json",{"epoch":epoch,"source_populations":native.get("roots",{}),
        "preimport_type_crosswalk":cross,"proof_identity":"OPEN",
        "authority":"SOURCE_PROVENANCE_AND_TYPE_CONTACTS_NOT_PREIMPORT_PROOF"})
    by={}
    for r in qualified:
        if not r.get("accepted_compression"):continue
        k=r["target"]
        if k not in by or r["closure"]["candidate_count"]<by[k]["closure"]["candidate_count"]:by[k]=r
    write(out/"MINIMAL_KNOWN_CUTS.json",{"epoch":epoch,"records":[{"target":k,"candidate":v["candidate"],
          "freeze_sha256":v["freeze_sha256"],"closure":v["closure"],"proof_expression_sha256":v.get("proof_expression_sha256"),
          "label":"PROVED_EXACT_COMPARABLE_RECONSTRUCTION"} for k,v in sorted(by.items())],
          "authority":"SMALLEST_OBSERVED_QUALIFIED_NOT_GLOBAL_MINIMUM"})
    routes=optional(out/"HISTORICAL_REOPENING.json",{"routes":[]})
    write(out/"HISTORICAL_ROUTE_DISPOSITIONS.json",{"epoch":epoch,"routes":routes["routes"],
        "authority":"EXACT_TARGET_SCOPE_HISTORICAL_CLOSURE_REQUIRES_REVIEW","RH":"OPEN"})
    gener=generation_receipt if generation_receipt is not None else general_receipt(general,epoch)
    write(out/"PROVIDER_GENERATIONS.json",gener)
    unresolved={"epoch":epoch,"missing_lanes":summary["missing_lanes"],"outcomes":summary["outcomes"],
        "rejected_evidence":summary.get("rejected_evidence",[]),"provider_stopping_reason":gener["stopping_reason"],
        "external_original":"OPTIONAL_HISTORICAL_NOT_EXECUTED","cross_epoch_proof_identity":"OPEN_NO_TRANSPORT_CLAIM",
        "RH":"OPEN","C1":"OPEN","Step4":"OPEN","mathematical_exhaustiveness":False}
    write(out/"UNRESOLVED_RESEARCH.json",unresolved)
    if (out/"QUALIFIED_PROOF_UNION.json").is_file():
        from .cut_frontier import build
        build(products,out,epoch)
    return gener
