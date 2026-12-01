"""Build the existing approved V2 corpus packet from local reviewed exports.

No Drive credentials, publishing, guessed source versions, or inferred equivalence.
The operator supplies exact paths, source versions, recursive listing and byte locators.
"""
from __future__ import annotations
import argparse,hashlib,shutil
from pathlib import Path
from .policy import REPO,read,OPEN,historical_leads
from .corpus_input_v2 import APPROVAL,MAX_PACKET_BYTES,validate,checked_path
from ..opica_round7_unified_compression.common import load,require,sha,write,safe_output,git
def build(source,request,out):
    source=source.resolve();request=load(request);out=out.resolve()
    require(not out.is_relative_to(REPO) and not out.is_relative_to(source) and not source.is_relative_to(out),"corpus output must be separate and private")
    require(request["schema"]=="OPICA_MSM_LOCAL_CORPUS_BUILD_V1" and request["approval"]==APPROVAL,
            "explicit owner approval required to prepare publication-compatible packet; no upload performed")
    anchors=read("ANCHORS.json");expected={r["id"]:r for r in anchors["external"]}
    require(len(request["records"])==len(expected) and {r["id"] for r in request["records"]}==set(expected),"incomplete or duplicate external source groups")
    out=safe_output(out);used=set();files={};records=[];total=0
    def copy(item,destination):
        nonlocal total
        p=checked_path(source,item["local_path"],used)
        require(isinstance(item["version"],str) and bool(item["version"].strip()),"reviewed source version missing")
        dest=out/destination;dest.parent.mkdir(parents=True,exist_ok=True)
        require(not dest.exists(),"duplicate packet member")
        total+=p.stat().st_size;require(total<=MAX_PACKET_BYTES,"corpus packet size bound")
        shutil.copyfile(p,dest)
        require(sha(p)==sha(dest),"source changed during copy")
        return {"path":destination,"size":dest.stat().st_size,"sha256":sha(dest),"version":item["version"]}
    for item in sorted(request["records"],key=lambda x:x["id"]):
        i=item["id"];uri=expected[i]["uri"]
        require(item["uri"]==uri,"historical source URI differs")
        folder="/folders/" in uri
        if folder:
            require(item["listing_complete"] is True and item["members"],"recursive listing not reviewed")
            rows=[];ids=set();paths=set()
            for n,m in enumerate(item["members"]):
                mid=m["source_id"];rel=m["relative_path"]
                require(mid and mid not in ids and rel and rel not in paths,"duplicate recursive source member")
                ids.add(mid);paths.add(rel)
                r=copy(m,f"records/{i}/member-{n:06d}.bin")
                rows.append({**r,"source_id":mid,"relative_path":rel});files[(i,mid)]=out/r["path"]
            rel=f"records/{i}/folder.json";write(out/rel,{"schema":"OPICA_MSM_RECURSIVE_FOLDER_V1","uri":uri,
                "listing_complete":True,"members":rows})
            r={"path":rel,"version":item["version"],"size":(out/rel).stat().st_size,"sha256":sha(out/rel)}
        else:
            r=copy(item,f"records/{i}/source.bin");files[(i,None)]=out/r["path"]
        records.append({**r,"id":i,"uri":uri,"kind":"folder" if folder else "file"})
    repo_anchors={x["id"]:x for x in anchors["repository"]}
    mappings=[]
    for r in request["mappings"]:
        key=(r["anchor"],r.get("member"));start,end=r["start_byte"],r["end_byte"]
        require(type(start)is int and type(end)is int and 0<=start<end and end-start<=65536,"invalid source excerpt")
        if key[0] in repo_anchors:
            require(key[1] is None,"repository member not permitted")
            raw=git("show",anchors["base"]+":"+repo_anchors[key[0]]["path"])
            require(end<=len(raw),"repository excerpt out of bounds");excerpt=raw[start:end]
        else:
            with files[key].open("rb") as f:f.seek(start);excerpt=f.read(end-start)
            require(len(excerpt)==end-start,"source excerpt out of bounds")
        got=hashlib.sha256(excerpt).hexdigest()
        require(r["excerpt_sha256"]==got,"reviewed excerpt changed; do not silently repin")
        mappings.append(r)
    write(out/"manifest.json",{"schema":"OPICA_MSM_CORPUS_INPUT_V2","approval":APPROVAL,"records":records,"mappings":mappings})
    dispositions,verified,manifest=validate(out,anchors)
    require(len(dispositions)==len(expected) and {r["lead"] for r in verified}>={r["id"] for r in historical_leads() if r["mandatory"]},"required historical mapping incomplete")
    return {"status":"LOCAL_PACKET_VERIFIED_NOT_UPLOADED","manifest_sha256":manifest,"records":len(dispositions),"mappings":len(verified),"claims":OPEN}
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("source",type=Path);a.add_argument("request",type=Path);a.add_argument("out",type=Path)
    x=a.parse_args();print(build(x.source,x.request,x.out))
