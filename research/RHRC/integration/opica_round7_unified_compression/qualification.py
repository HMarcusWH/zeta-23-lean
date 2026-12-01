"""Successor interface to the existing isolated OPICA execution and replay.

An atlas contact or discovery plan is not an approved theorem. This entry
point requires an explicit reviewed target/menu freeze, an exact source
snapshot and an actual production worker environment. It does not accept
arbitrary Lean code from a candidate or promote a proof to RH admission.
"""
from __future__ import annotations
import argparse
from pathlib import Path
from .common import digest, identity, load, require, safe_output, sha, write
from ..opica_composition.contracts import (CompositionProposal, SnapshotIdentity,
        TargetSpec, WorkerConfig, AttemptArtifacts)
from ..opica_composition.executor import execute_attempt, worker_environment
from ..opica_composition.evidence import verify_application
from ..opica_composition.proposals import used_constant_ids
from ..opica_composition.snapshot import check_snapshot

def frozen_inputs(plan, approval, snapshot, worker):
    require(approval["schema"]=="OPICA_R7_REVIEWED_TARGET_FREEZE_V1" and
            approval["authority"]=="REVIEWED_FROZEN","reviewed target freeze required")
    require(snapshot.source_policy=="REVIEWED_FROZEN" and snapshot.profile_id=="OPICA_UNIFIED_COMPRESSION_R7_V1",
            "wrong successor source snapshot")
    require(identity(Path(snapshot.repo))=={"head":snapshot.commit,"tree":snapshot.tree}
            and approval["head"]==snapshot.commit and approval["tree"]==snapshot.tree,
            "review source differs")
    require(approval["snapshot_digest"]==snapshot.digest and approval["plan_sha256"]==digest(plan)
            and approval["expected_type_hash"]==plan["target_type_sha256"],
            "reviewed target/menu differs")
    require(worker.production is True and worker_environment(worker)==snapshot.environment["worker_environment"],
            "unqualified worker environment")
    check_snapshot(snapshot)
    target=TargetSpec.from_dict(plan["target"])
    require(target.expected_type_hash==approval["expected_type_hash"] and target.target_id==plan["id"],
            "reviewed target type differs")
    # The approval binds the complete independently specified constant table,
    # including each origin, role, and the exact frozen target allowlist.
    table=approval["constant_table"]
    require({r["id"]:r["declaration"] for r in table}==target.allowed_constants
            and len(table)==len(target.allowed_constants),"approved constant table differs")
    return target,table

def qualify(plan_path,approval_path,snapshot_path,worker_path,out):
    plan,approval=load(plan_path),load(approval_path)
    snapshot=SnapshotIdentity.from_dict(load(snapshot_path))
    worker=WorkerConfig.from_dict(load(worker_path))
    target,table=frozen_inputs(plan,approval,snapshot,worker)
    out=safe_output(out)
    results=[]
    for i,row in enumerate(plan["candidates"]):
        require(set(used_constant_ids(row["term_plan"]))<=set(target.allowed_constants),"candidate escaped frozen menu")
        proposal=CompositionProposal(row["action_id"],target.target_id,snapshot.generation,row["term_plan"])
        attempt=execute_attempt(proposal,target,snapshot,out/f"attempt-{i:04d}",worker=worker,constant_table=table)
        result={"id":row["action_id"],"producer_status":attempt.status,"producer_receipt":attempt.digest}
        if attempt.status=="PROVED_CONDITIONAL":
            verified=verify_application(attempt,target,snapshot,out/f"replay-{i:04d}",worker=worker)
            result.update({"independent_status":verified.status,"independent_receipt":verified.to_dict(),
                           "compression_authority":"PENDING_FULL_TRANSITIVE_CLOSURE_AND_ALTERNATE_KERNEL"})
        results.append(result)
        write(out/f"result-{i:04d}.json",result)
    write(out/"QUALIFICATION_RESULTS.json",{"schema":"OPICA_R7_ISOLATED_APPLICATIONS_V1",
          "snapshot":snapshot.digest,"review":sha(approval_path),"target":target.digest,
          "results":results,"accepted_compressions":[],"RH":"OPEN",
          "remaining_gate":"COMPARE_COMPLETE_TRANSITIVE_DEPENDENCIES_AND_QUALIFY_ALTERNATE_KERNEL"})

if __name__=="__main__":
    p=argparse.ArgumentParser()
    for name in ("plan","approval","snapshot","worker","out"):p.add_argument(name,type=Path)
    a=p.parse_args();qualify(a.plan,a.approval,a.snapshot,a.worker,a.out)
