"""Source-pinned pre-import attribution; no cross-epoch proof identity."""
from collections import Counter
from .common import HERE,REPO,git,identity,load,require,write,digest

def module_blobs(ref,repo=REPO):
    result={}
    for entry in git("ls-tree","-r","-z",ref,repo=repo).split(b"\0"):
        if not entry:continue
        attrs,path=entry.decode().split("\t",1)
        mode,kind,blob=attrs.split()
        if path.endswith(".lean") and (path=="Zeta23.lean" or path.startswith(("Zeta23/","Zeta23Arithmetic/","Zeta23WindowArithmetic/"))):
            require(mode=="100644" and kind=="blob","nonregular mathematical source")
            result[path[:-5].replace("/",".")]=blob
    return result

def baseline(repo=REPO):
    policy=load(HERE/"PREIMPORT_BASELINE.json")
    head=policy["head"];tree=policy["tree"]
    require(git("rev-parse",head+"^{tree}",repo=repo).decode().strip()==tree,"pre-import tree mismatch")
    git("merge-base","--is-ancestor",head,"HEAD",repo=repo)
    old=module_blobs(head,repo)
    require(bool(old) and not any(m.startswith(("Zeta23Arithmetic","Zeta23WindowArithmetic")) for m in old),"arithmetic present in pre-import source baseline")
    return policy,old

def classify(module,old,new,effective):
    if module=="Zeta23Arithmetic" or module.startswith("Zeta23Arithmetic."):return "A_ATTRIBUTED_COMPACT"
    if module=="Zeta23WindowArithmetic" or module.startswith("Zeta23WindowArithmetic."):return "A_ATTRIBUTED_DIRECT"
    if not (module=="Zeta23" or module.startswith("Zeta23.")):return "M_STANDARD_EXTERNAL"
    if module not in new:return "UNRESOLVED_NATIVE_MODULE"
    if module not in old:return "N1_NEW_NATIVE_MODULE"
    if old[module]!=new[module]:return "N0_N1_CHANGED_SOURCE_MODULE_UNRESOLVED"
    row=effective.get(module,{})
    if row.get("disposition")!="EXACT":return "N0_SOURCE_MATCH_EFFECTIVE_OVERLAY_OR_ABSENT"
    return "N0_IDENTICAL_SOURCE_MODULE"

def first_donor_edges(graph,root):
    # Stop at the first attributed dependency; do not traverse its subgraph.
    donor="(module='Zeta23Arithmetic' OR module LIKE 'Zeta23Arithmetic.%' OR module='Zeta23WindowArithmetic' OR module LIKE 'Zeta23WindowArithmetic.%')"
    if graph.db.execute("SELECT 1 FROM node WHERE name=? AND "+donor,(root,)).fetchone():
        return []
    sql=("WITH RECURSIVE reach(name) AS (SELECT ? UNION SELECT e.dst FROM reach r "
         "JOIN edge e ON e.src=r.name JOIN node n ON n.name=e.dst WHERE NOT "+donor+") "
         "SELECT DISTINCT e.src,e.dst,e.channel FROM reach r JOIN edge e ON e.src=r.name "
         "JOIN node n ON n.name=e.dst WHERE "+donor+" ORDER BY e.src,e.dst,e.channel")
    return [{"from":a,"to":b,"channel":c} for a,b,c in graph.db.execute(sql,(root,))]

def report(graph,inventory,out):
    policy,old=baseline();new=module_blobs("HEAD")
    origins=dict(graph.db.execute("SELECT name,module FROM node"))
    classes={m:classify(m,old,new,inventory) for m in set(origins.values())}
    rows=[{"module":m,"population":classes[m],"preimport_blob":old.get(m),
           "current_blob":new.get(m),"effective":inventory.get(m)} for m in sorted(classes)]
    roots={}
    for r in load(HERE/"ROOTS.json")["roots"]:
        n=r["declaration"]
        if n not in origins:
            roots[r["id"]]={"status":"MISSING"};continue
        members=graph.closure(n)
        counts=Counter(classes[origins[name]] if name in origins else "MISSING_COMPILER_IDENTITY" for name in members)
        donor=first_donor_edges(graph,n)
        roots[r["id"]]={"declaration":n,"closure_count":len(members),"populations":dict(counts),
                        "root_population":classes[origins[n]],"first_attributed_edges":donor,
                        "complete":graph.check_closed(members)}
    write(out/"PREIMPORT_PROVENANCE.json",{"schema":"OPICA_R7_PREIMPORT_PROVENANCE_V1",
          "baseline":policy,"current":identity(),"baseline_module_count":len(old),
          "baseline_inventory_sha256":digest(old),"module_population_counts":dict(Counter(classes.values())),
          "module_inventory":rows,"roots":roots,
          "limitation":"Same source module is not a same-epoch compiler identity; changed modules and overlays remain unresolved. Counts are source-provenance partitions, not authorship or mathematical distance. No proof-term transport."})
