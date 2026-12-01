"""Fresh disposable native-source restrictions, not a cross-epoch identity claim."""
from __future__ import annotations
from contextlib import contextmanager
from pathlib import Path
import re
import shutil
from .policy import REPO,OPEN,read
from ..opica_round7_unified_compression.common import git,require,digest,sha,write
from ..opica_round7_unified_compression.provenance import baseline,module_blobs
from ..opica_round7_unified_compression.stage_overlay import inventory

AUDIT_ROOTS=("Zeta23.RHRC.OpicaComposition.Elaborate","Zeta23.RHRC.OpicaComposition.Export",
             "Zeta23.RHRC.OpicaTypeExprExport","Zeta23.OPICANativeTerminal.AuditCore")
def native_source(stage):
    paths={}
    for path in sorted((stage/"Zeta23").rglob("*.lean")):
        mod=path.relative_to(stage).as_posix()[:-5].replace("/",".");paths[mod]=path
    if (stage/"Zeta23.lean").is_file():paths["Zeta23"]=stage/"Zeta23.lean"
    return paths

def select(stage,scope):
    require(scope in {"PREIMPORT_STRICT","PREIMPORT_PLUS_ENUMERATED_GLUE"},"unreviewed historical projection")
    p,old=baseline();current=module_blobs("HEAD");paths=native_source(stage)
    strict=set()
    for module,path in paths.items():
        if module not in old or old[module]!=current.get(module):continue
        rel=path.relative_to(stage).as_posix()
        if path.read_bytes()==git("show",p["head"]+":"+rel):strict.add(module)
    glue=set(read("ABLATION_POLICY.json")["relaxed_glue_modules"]) if scope=="PREIMPORT_PLUS_ENUMERATED_GLUE" else set()
    require(glue<=paths.keys(),"enumerated glue module missing")
    allowed=strict|glue
    # Evaluator source dependencies are retained only as tools. They are NOT
    # mathematical donors unless independently in allowed.
    tool=set();todo=list(AUDIT_ROOTS)
    while todo:
        n=todo.pop()
        if n in tool or n not in paths:continue
        tool.add(n)
        for line in paths[n].read_text(encoding="utf-8").splitlines():
            match=re.match(r"^\s*(?:public |private )?import\s+(Zeta23(?:\.[A-Za-z0-9_']+)+)\s*$",line)
            if match:todo.append(match.group(1))
    require(strict,"preimport exact-source population absent")
    return p,paths,strict,glue,allowed,tool

@contextmanager
def restrict(stage,out,scope):
    out.mkdir();p,paths,strict,glue,allowed,tools=select(stage,scope)
    kept=allowed|tools;removed={n:path for n,path in paths.items() if n not in kept}
    before=inventory(stage);backup=out/"removed-source";backup.mkdir()
    build=stage/".lake/build"
    require(not build.is_symlink(),"linked project build refused")
    # Disposable job-local objects cannot carry a proof across source restrictions.
    if build.exists():shutil.rmtree(build)
    try:
        for n,path in removed.items():
            dest=backup/path.relative_to(stage);dest.parent.mkdir(parents=True,exist_ok=True)
            path.rename(dest)
        after=inventory(stage)
        require(set(before)-set(after)=={p.relative_to(stage).as_posix() for p in removed.values()} and
                all(before[n]==v for n,v in after.items()),"projection changed retained source")
        record={"schema":"OPICA_MSM_PROJECTION_V1","scope":scope,"baseline":p,
                "strict_modules":sorted(strict),"new_glue":sorted(glue),"audit_only":sorted(tools-allowed),
                "allowed_modules":sorted(allowed),"removed":sorted(removed),
                "effective_source_digest":digest(after),"retained_source_hashes":after,
                "comparison":"NONCOMPARABLE_UNTIL_EXACT_PROJECTED_REFERENCE_OR_REVIEWED_TRANSPORT",
                "status":"SOURCE_RESTRICTION_ONLY_REQUIRES_ACTUAL_COMPILER_REPLAY","claims":OPEN}
        write(out/"PROJECTION.json",record)
        yield allowed,record
    finally:
        if build.exists():shutil.rmtree(build)
        for n,path in removed.items():
            dest=backup/path.relative_to(stage)
            if dest.is_file():
                path.parent.mkdir(parents=True,exist_ok=True);dest.rename(path)
        shutil.rmtree(backup);require(inventory(stage)==before,"historical projection failed to restore source")
