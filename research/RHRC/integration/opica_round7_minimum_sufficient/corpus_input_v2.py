"""Explicit owner-approved, hash-pinned research input. Never publish private Drive bytes automatically."""
from __future__ import annotations
import argparse
import os
import re
import shutil
import subprocess
from pathlib import Path, PurePosixPath
from .policy import read,OPEN,historical_leads,targets
from ..opica_round7_unified_compression.common import HERE as BASE
from ..opica_round7_unified_compression.common import load,loads,require,sha,digest,git,write
from ..opica_round7_unified_compression.receipt_intake import safe_zip

REPO_SLUG="HMarcusWH/zeta-23-lean"
APPROVAL="OWNER_APPROVED_PUBLIC_ACTIONS_INPUT"
MAX_ARCHIVE=2*1024**3

MAX_SHARDS=64
MAX_PACKET_BYTES=12*1024**3

def download_artifact(root,artifact,expected):
    require(type(artifact) is int and artifact>0 and re.fullmatch(r"[0-9a-f]{64}",expected),
            "invalid corpus artifact identity")
    root.mkdir(exist_ok=False)
    meta=loads(subprocess.check_output(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{artifact}"],timeout=90))
    require(meta["id"]==artifact and not meta["expired"] and
            meta["digest"]=="sha256:"+expected and 0<meta["size_in_bytes"]<=MAX_ARCHIVE,
            "approved corpus artifact metadata differs")
    archive=root/"packet.zip"
    with archive.open("xb") as stream:
        subprocess.run(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{artifact}/zip"],
                       stdout=stream,timeout=900,check=True)
    require(sha(archive)==expected,"approved corpus ZIP digest differs")
    payload=root/"packet";safe_zip(archive,payload);archive.unlink()
    return payload,{"artifact_id":artifact,"archive_sha256":expected,"approval":APPROVAL,
                    "producer_run":meta["workflow_run"]["id"],"producer_head":meta["workflow_run"]["head_sha"]}

def shard_index(index,top):
    require(set(index)=={"schema","approval","packet_manifest_sha256","shards"}
            and index["schema"]=="OPICA_MSM_CORPUS_SHARD_INDEX_V1" and index["approval"]==APPROVAL
            and re.fullmatch(r"[0-9a-f]{64}",index["packet_manifest_sha256"]),"unreviewed corpus shard index")
    entries=index["shards"]
    require(isinstance(entries,list) and 1<=len(entries)<=MAX_SHARDS,"invalid corpus shard denominator")
    ids=set()
    for r in entries:
        require(set(r)=={"artifact_id","archive_sha256"} and type(r["artifact_id"]) is int
                and r["artifact_id"]>0 and r["artifact_id"] not in ids and r["artifact_id"]!=top
                and re.fullmatch(r"[0-9a-f]{64}",r["archive_sha256"]),"invalid or duplicate corpus shard")
        ids.add(r["artifact_id"])
    return entries

def assemble_shards(root,index,top,fetch=download_artifact):
    entries=shard_index(index,top);packet=root/"assembled";packet.mkdir()
    used=set();total=0;receipts=[]
    for i,r in enumerate(entries):
        part=root/f"shard-{i:03d}"
        source,receipt=fetch(part,r["artifact_id"],r["archive_sha256"])
        require(receipt["artifact_id"]==r["artifact_id"] and receipt["archive_sha256"]==r["archive_sha256"]
                and receipt["approval"]==APPROVAL,"corpus shard receipt differs")
        files=sorted(p for p in source.rglob("*") if p.is_file() or p.is_symlink())
        require(files and not (source/"SHARDS.json").exists(),"empty or nested corpus shard")
        for p in files:
            rel=p.relative_to(source).as_posix()
            checked_path(source,rel,used)
            total+=p.stat().st_size
            require(total<=MAX_PACKET_BYTES,"aggregate corpus resource limit")
            dest=packet/rel
            require(not dest.exists(),"overlapping corpus shard paths")
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.move(p,dest)
        receipts.append(receipt);shutil.rmtree(part)
    require("manifest.json" in used and sha(packet/"manifest.json")==index["packet_manifest_sha256"],
            "assembled corpus manifest digest differs")
    return packet,receipts

def artifact_input(root):
    artifact=os.environ.get("MSM_CORPUS_ARTIFACT_ID","")
    expected=os.environ.get("MSM_CORPUS_ARTIFACT_SHA256","")
    approval=os.environ.get("MSM_CORPUS_PUBLIC_APPROVAL","")
    if not artifact and not expected and not approval:return None,None
    require(artifact.isdecimal() and re.fullmatch(r"[0-9a-f]{64}",expected)
            and approval==APPROVAL,"corpus artifact missing explicit owner approval or digest")
    root.mkdir(exist_ok=False)
    source,receipt=download_artifact(root/"index-or-packet",int(artifact),expected)
    if not (source/"SHARDS.json").exists():
        return source,receipt
    require(list(source.iterdir())==[source/"SHARDS.json"],"corpus shard index contains extra payload")
    index=load(source/"SHARDS.json")
    packet,receipts=assemble_shards(root,index,int(artifact))
    return packet,{**receipt,"mode":"SHARDED_APPROVED_PACKET","index_sha256":sha(source/"SHARDS.json"),
                   "packet_manifest_sha256":index["packet_manifest_sha256"],"shards":receipts}

def checked_path(root,relative,used):
    require(isinstance(relative,str) and relative and not relative.startswith("/") and "\\" not in relative
            and all(x not in {"",".",".."} for x in relative.split("/"))
            and PurePosixPath(relative).as_posix()==relative,"invalid corpus relative path")
    p=root/relative
    require(p.resolve().is_relative_to(root.resolve()) and p.is_file()
            and not any(q.is_symlink() for q in (p,*[x for x in p.parents if x.is_relative_to(root)]))
            and relative not in used,"corpus path escape, duplicate or missing member")
    used.add(relative)
    return p

def checked_bytes(root,row,used):
    p=checked_path(root,row["path"],used)
    require(type(row["size"]) is int and row["size"]>=0 and p.stat().st_size==row["size"]
            and re.fullmatch(r"[0-9a-f]{64}",row["sha256"]) and sha(p)==row["sha256"]
            and isinstance(row["version"],str) and bool(row["version"].strip()),"corpus version or bytes differ")
    return p

def validate(root,anchors):
    """Authenticate explicit file versions and recursive folder manifests.
    A declared recursive inventory is an operator attestation, not a live Drive API proof.
    """
    root=root.resolve();used=set()
    manifest_path=checked_path(root,"manifest.json",used)
    packet=load(manifest_path)
    require(packet["schema"]=="OPICA_MSM_CORPUS_INPUT_V2" and packet["approval"]==APPROVAL,
            "unreviewed corpus packet")
    expected={x["id"]:x for x in anchors["external"]}
    records={};files={};dispositions=[]
    for row in packet["records"]:
        i=row["id"]
        require(i in expected and i not in records and row["uri"]==expected[i]["uri"],"unreviewed/duplicate corpus record")
        records[i]=row
        p=checked_bytes(root,row,used)
        folder="/folders/" in row["uri"]
        require(row["kind"]==("folder" if folder else "file"),"file/folder corpus type differs")
        if folder:
            inventory=load(p)
            require(inventory["schema"]=="OPICA_MSM_RECURSIVE_FOLDER_V1" and inventory["uri"]==row["uri"]
                    and inventory["listing_complete"] is True and inventory["members"],
                    "folder record lacks reviewed recursive inventory")
            member_ids=set();member_paths=set()
            for item in inventory["members"]:
                mid=item["source_id"];rel=item["relative_path"]
                require(isinstance(mid,str) and mid and mid not in member_ids and rel not in member_paths
                        and isinstance(rel,str) and rel and all(x not in {"",".",".."} for x in rel.split("/")),
                        "duplicate or invalid recursive member")
                member_ids.add(mid);member_paths.add(rel)
                files[(i,mid)]=checked_bytes(root,item,used)
            count=len(member_ids)
        else:
            files[(i,None)]=p;count=1
        dispositions.append({**expected[i],"status":"OPERATOR_BYTES_VERIFIED","authority":"SOURCE_ONLY",
                             "version":row["version"],"sha256":row["sha256"],"size":row["size"],
                             "member_count":count,"folder_inventory_attested":folder})
    # Explicit reviewed source locators, not generated theorem commands.
    leads={x["id"]:x for x in historical_leads()}
    repo_anchors={x["id"]:x for x in anchors["repository"]}
    mappings=[];seen=set()
    template_keys={t["template_id"]+":"+tid:t for t in read("INTERFACE_TEMPLATES.json")["templates"] for tid in t["targets"]}
    target_ids={t["id"] for t in targets()}|{t["id"] for t in load(BASE/"TARGETS.json")["targets"]}
    for item in packet.get("mappings",[]):
        lead=leads.get(item["lead"]);a=item["anchor"];member=item.get("member");review=item.get("execution_review")
        if lead is not None:
            require(item["target"]==lead["target"] and any(a==x or a.startswith(x) and x in {"H18","H20","H21","H22"}
                        for x in lead["anchors"]),"mapping outside frozen lead/target scope")
        else:
            require(item["lead"] is None and isinstance(review,dict) and review["kind"]=="template" and
                    review["key"] in template_keys and item["target"] in template_keys[review["key"]]["targets"],
                    "unreviewed standalone template locator")
        if a in repo_anchors:
            require(member is None,"repository source member differs")
            raw=git("show",anchors["base"]+":"+repo_anchors[a]["path"])
        else:
            require((a,member) in files,"mapping source member unavailable")
            raw=files[(a,member)].read_bytes()
        start,end=item["start_byte"],item["end_byte"]
        require(type(start) is int and type(end) is int and 0<=start<end<=len(raw)
                and end-start<=65536,"invalid reviewed source span")
        import hashlib
        require(hashlib.sha256(raw[start:end]).hexdigest()==item["excerpt_sha256"],"historical source locator bytes differ")
        review=item.get("execution_review")
        if review is not None:
            require(isinstance(review,dict) and review["schema"]=="OPICA_MSM_REVIEWED_SOURCE_EXECUTION_V1"
                    and review["relation"]=="EXACT_HISTORICAL_OBLIGATION" and review["target"] in target_ids
                    and review["source_excerpt_sha256"]==item["excerpt_sha256"]
                    and all(re.fullmatch(r"[0-9a-f]{64}",review[k]) for k in ("type_sha256","type_expression_sha256","target_policy_sha256","supplier_scope_sha256"))
                    and isinstance(review["assumption_scope_review"],str) and review["assumption_scope_review"].strip(),
                    "reviewed source execution contract differs")
            if review["kind"]=="lead":
                require(lead is not None and review["key"]==lead["id"] and review["role"] is None and review["target"]==item["target"],"historical review role differs")
            else:
                require(review["kind"]=="template" and review["key"] in template_keys,"unreviewed template contract")
                spec=template_keys[review["key"]]
                require(review["role"] in spec["prerequisite_proofs"] and
                        any(a==x or a.startswith(x) and x in {"H18","H20","H21","H22"} for x in spec["anchors"]),
                        "template source or prerequisite role differs")
        key=(item["lead"],a,member,start,end,digest(review) if review is not None else None)
        require(key not in seen,"duplicate source mapping");seen.add(key)
        mappings.append({**item,"source_sha256":hashlib.sha256(raw).hexdigest(),
                         "status":"SOURCE_LOCATOR_VERIFIED_REVIEWED_MAPPING_NOT_PROOF"})
    observed={x.relative_to(root).as_posix() for x in root.rglob("*") if x.is_file() or x.is_symlink()}
    require(observed==used,"unreviewed corpus packet members")
    return dispositions,mappings,sha(manifest_path)
