"""Construct explicit, acyclic R7 obligation routes from exact graph data."""
from research.RHRC.integration.opica_round7_unified_compression.common import digest, require

def route(root,target,contacts,graph):
    # An existing proof dependency is evidence of one construction, not a
    # necessary premise for all proofs of its conclusion.
    kind=target.get("kind","type")
    deps=[n for n, in graph.db.execute(
        "SELECT dst FROM edge WHERE src=? AND channel='value_refs' ORDER BY dst",(root,))] if kind=="type" else []
    nodes=[{"id":root,"role":"TARGET","inputs":[],"status":"OPEN_RECONSTRUCTION" if kind=="type" else "OPEN_NEW_CONDITIONAL"}]
    for n in deps:
        if n!=root:
            nodes.append({"id":n,"role":"BASELINE_OBLIGATION","inputs":[],
                          "status":"AVAILABLE_BASELINE_NOT_NECESSARY"})
    by={n["id"]:n for n in nodes}
    by[root]["inputs"]=[n for n in deps if n in by and n!=root]
    require(len(by)==len(nodes),"duplicate route node")
    return {"id":digest({"root":root,"target":target["id"]}),"target":target["id"],
            "nodes":nodes,"candidate_contacts":[r["name"] for r in contacts if r["eligible"]],
            "excluded_supplier":target["exclude_supplier"],"phase":"DISCOVERY",
            "status":"OPEN","proof_authority":False}
