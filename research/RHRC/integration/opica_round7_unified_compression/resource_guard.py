"""Time/disk guards for the disposable R7 hosted runners.

A resource stop preserves diagnostics; it is never a mathematical rejection.
Reserve wall time for source verification, manifests and artifact uploads.
"""
from __future__ import annotations
import os
import shutil
import time
from pathlib import Path

RESERVE_BYTES=3*1024**3
RESERVE_INODES=25000
MAX_LOG_BYTES=1024**3

def remaining(requested):
    deadline=os.environ.get("R7_JOB_DEADLINE_UNIX")
    if deadline is None:return max(0,int(requested))
    reserve=int(os.environ.get("R7_JOB_RESERVE_SECONDS","900"))
    return max(0,min(int(requested),int(float(deadline)-time.time()-reserve)))

def disk_reason(path):
    if os.environ.get("GITHUB_ACTIONS")!="true":return None
    p=Path(path)
    while not p.exists():p=p.parent
    stats=os.statvfs(p)
    if shutil.disk_usage(p).free<RESERVE_BYTES:return "DISK_RESERVE"
    if stats.f_files and stats.f_favail<RESERVE_INODES:return "INODE_RESERVE"
    return None

def stop_reason(stage,log):
    if log.stat().st_size>MAX_LOG_BYTES:return "LOG_BYTES"
    return disk_reason(stage) or disk_reason(log.parent)
