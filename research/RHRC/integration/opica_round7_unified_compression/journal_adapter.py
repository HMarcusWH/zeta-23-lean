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
    require(record["schema"]=="OPICA_R7_EXECUTION_V1" and record["epoch"]==epoch,"execution epoch/schema differs")
    path=folder/"RESEARCH_JOURNAL.jsonl"
    require(replay(path)==record["journal_replay"],"journal receipt drift")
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
        require(load(file)==row and sha(file)==finished[key]["receipt"] and row["status"]==finished[key]["status"],
                "candidate receipt/journal mismatch")
    require(seen==set(finished) and len(seen)==record["attempts"],"attempt denominator mismatch")
    return record
