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
