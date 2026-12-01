"""Append-only, hash-linked R7 research journal, independently replayable."""
from __future__ import annotations
from pathlib import Path
from .common import canonical,digest,loads,require
ZERO="0"*64

class Journal:
    def __init__(self,path):
        self.path=Path(path);self.previous=ZERO;self.revision=0
        self.stream=self.path.open("xb")
    def append(self,event,payload):
        body={"revision":self.revision+1,"previous":self.previous,"event":event,"payload":payload}
        body["event_hash"]=digest(body)
        self.stream.write(canonical(body));self.stream.flush()
        self.previous=body["event_hash"];self.revision+=1
    def close(self):self.stream.close()

def replay(path):
    previous=ZERO;revision=0
    with Path(path).open("rb") as stream:
        for line in stream:
            row=loads(line);value=row.pop("event_hash")
            require(row["revision"]==revision+1 and row["previous"]==previous and digest(row)==value,
                    "research journal replay failed")
            previous=value;revision+=1
    return {"events":revision,"head":previous}

def verify_execution(folder,epoch):
    """Bind every claimed candidate to the retained exact journal/artifact.
    A self-consistent wrapper or a bare green status cannot replace replay."""
    from .common import load,sha
    from .transport import verify
    verify(folder)
    record=load(folder/"EXECUTION_RESULTS.json")
    require(record["schema"] in {"OPICA_R7_EXECUTION_V1","OPICA_R8_EXECUTION_V1"} and record["epoch"]==epoch,"execution epoch/schema differs")
    if epoch.get("execution_contract"):require(record["schema"]==epoch["execution_contract"],"old execution contract in current epoch")
    path=folder/"RESEARCH_JOURNAL.jsonl"
    require(replay(path)==record["journal_replay"],"journal receipt drift")
    if record["schema"]=="OPICA_R8_EXECUTION_V1":
        from .work_ledger import validate
        require(validate(path,epoch,record["lane"])==record["work_ledger"],"work ledger differs")
        require(record["work_ledger"]["reported_outcomes"]==len(record["outcomes"]),"work ledger outcome denominator differs")
    finished={}
    for line in path.open("rb"):
        e=loads(line)
        if e["event"]=="ATTEMPT_FINISHED":
            payload=e["payload"];key=(payload["target"],payload["candidate"])
            require(key not in finished,"duplicate finished attempt")
            finished[key]=payload
    seen=set()
    for row in record["outcomes"]:
        require(row["target"]==record["lane"],"outcome target differs")
        if not row.get("candidate"):continue
        key=(row["target"],row["candidate"])
        require(key not in seen and key in finished,"candidate missing from exact journal")
        seen.add(key)
        artifact=row["artifact"]
        require(Path(artifact).name==artifact and artifact.startswith(record["lane"]+"-attempt-"),"attempt artifact path differs")
        file=folder/artifact/"result.json"
        if "attempt_manifest_sha256" in finished[key]:
            verify(folder/artifact)
            require(sha(folder/artifact/"TRANSPORT_MANIFEST.json")==finished[key]["attempt_manifest_sha256"],"attempt manifest differs")
        require(load(file)==row and sha(file)==finished[key]["receipt"] and row["status"]==finished[key]["status"],
                "candidate receipt/journal mismatch")
    require(seen==set(finished) and len(seen)==record["attempts"],"attempt denominator mismatch")
    return record

def recover_partial(folder,epoch,lane):
    """Read-only recovery of completed attempt checkpoints; no proof admission."""
    from .common import load,sha
    from .transport import verify
    journal=folder/"RESEARCH_JOURNAL.jsonl"
    recovered=[];errors=[]
    if not journal.is_file():return {"lane":lane,"status":"NO_JOURNAL","records":[]}
    try:
        # An incomplete final line is not an authenticated event.
        previous=ZERO;revision=0;start=False
        with journal.open("rb") as stream:
            for line in stream:
                if not line.endswith(b"\n"):errors.append("TRUNCATED_FINAL_EVENT");break
                event=loads(line);h=event.pop("event_hash")
                require(event["revision"]==revision+1 and event["previous"]==previous and digest(event)==h,"partial journal chain differs")
                revision+=1;previous=h;payload=event["payload"]
                if event["event"]=="CAMPAIGN_LANE_STARTED":
                    require(not start and payload=={"epoch":epoch,"lane":lane},"partial lane epoch differs");start=True
                if event["event"]!="ATTEMPT_FINISHED":continue
                require(start and payload["target"]==lane,"partial attempt lane differs")
                matches=[]
                for path in folder.glob(lane+"-attempt-*"):
                    if (path/"result.json").is_file() and sha(path/"result.json")==payload["receipt"]:matches.append(path)
                require(len(matches)==1,"partial attempt receipt missing or ambiguous")
                path=matches[0];verify(path)
                require(payload.get("attempt_manifest_sha256")==sha(path/"TRANSPORT_MANIFEST.json"),"partial attempt manifest unbound")
                row=load(path/"result.json");require(row["candidate"]==payload["candidate"] and row["status"]==payload["status"],"partial attempt result differs")
                recovered.append(row)
    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append(str(exc)[:1000])
    return {"lane":lane,"status":"RECOVERED_PARTIAL_DIAGNOSTIC_ONLY","records":recovered,"errors":errors}
