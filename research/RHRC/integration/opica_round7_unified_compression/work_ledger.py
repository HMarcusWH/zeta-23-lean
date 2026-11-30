"""Validate the actual attempt state transitions, not only a journal hash chain."""
from .common import loads,require
def validate(path,epoch,lane):
    started={};finished={};first=False;harvest=None
    with path.open("rb") as stream:
        for line in stream:
            row=loads(line);event=row["event"];p=row["payload"]
            require(harvest is None,"event after lane harvest")
            if event=="CAMPAIGN_LANE_STARTED":
                require(not first and row["revision"]==1 and p=={"epoch":epoch,"lane":lane},"wrong lane start")
                first=True
            elif event=="ATTEMPT_STARTED":
                require(first and p["target"]==lane and p["candidate"] not in started,"invalid attempt start")
                started[p["candidate"]]=p
            elif event=="ATTEMPT_FINISHED":
                require(first and p["target"]==lane and p["candidate"] in started and p["candidate"] not in finished
                        and "attempt_manifest_sha256" in p,"invalid attempt completion")
                finished[p["candidate"]]=p
            elif event=="ADAPTIVE_SUBMENU":
                require(first and p["target"]==lane and p["parent_candidate"] in finished,"feedback has no completed parent")
            elif event=="LANE_HARVEST":
                require(first,"missing lane start");harvest=p
            else:raise ValueError("unknown journal event")
    require(first and harvest is not None and set(started)==set(finished) and harvest["attempts"]==len(finished),"incomplete attempt ledger")
    return {"started":len(started),"finished":len(finished),"reported_outcomes":harvest["outcomes"],"state":"COMPLETE_LEDGER"}
