"""Bind actual alternate invocation to the already qualified toolchain binaries."""
from pathlib import Path
import os
import subprocess
from .common import require,sha,load,write

def configure(stage,out=None):
    prefix=Path(subprocess.check_output(["lean","--print-prefix"],cwd=stage,text=True).strip()).resolve()
    bin_dir=prefix/"bin"
    names=("lake","lean","leanchecker","leanexport","nanoda_bin")
    tools={n:bin_dir/n for n in names}
    require(all(p.is_file() and os.access(p,os.X_OK) for p in tools.values()),"actual pinned alternate tools unavailable")
    expected={n:sha(p) for n,p in tools.items()}
    checker=Path(os.environ["RUNNER_TEMP"])/"r7-checker/checker-environment.json"
    receipt=load(checker)
    require(all(receipt["tools"].get(n)==h for n,h in expected.items()),"alternate tool bytes differ from checker preflight")
    require((checker.parent/"checker-preflight-pass.txt").read_text().strip()=="NATIVE_CHECKER_PREFLIGHT_PASS","checker preflight absent")
    require(receipt["tools"].get("bwrap")==sha("/usr/bin/bwrap"),"bwrap differs")
    # V7 ran preflight in a subshell: its PATH export never reached the
    # actual comparator, which then failed to find nanoda_bin.
    os.environ["PATH"]=str(bin_dir)+os.pathsep+os.environ.get("PATH","")
    os.environ["COMPARATOR_BWRAP"]="/usr/bin/bwrap"
    import shutil
    require(all(Path(shutil.which(n) or "").resolve()==p.resolve() for n,p in tools.items()),"alternate executable resolution differs")
    record={"status":"PASS_ACTUAL_CHECKER_PATH","prefix":str(prefix),"tools":expected,
            "preflight_receipt_sha256":sha(checker)}
    if out is not None:write(out,record)
    return record
