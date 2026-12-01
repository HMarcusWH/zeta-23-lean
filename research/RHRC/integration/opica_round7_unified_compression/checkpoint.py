"""Same-run batch continuation, with exact epoch and compiler-output reparse."""
import shutil
from pathlib import Path
from .common import load,write,require,sha
from .compiler_export import parse_log

def continuation(previous,epoch,inventory):
    root=Path(previous).resolve();prior=load(root/"epoch.json")
    if prior!=epoch:
        from .checkpoint_transport import verify_authorization
        verify_authorization(root,prior,epoch)
    require(load(root/"source-coverage.json")==inventory,"checkpoint module inventory mismatch")
    return root

def recover(previous,out,label,modules,roots=None):
    receipt=previous/("receipt-"+label.removeprefix("batch-")+".json")
    if not receipt.is_file():return None
    record=load(receipt)
    if record["status"]!="COMPLETE":return None
    require(record["batch"]==label and record["modules"]==sorted(modules),"checkpoint batch scope mismatch")
    source=previous/label
    require(source.is_dir() and not source.is_symlink(),"checkpoint batch unavailable")
    from .transport import verify,seal
    verify(source)
    require(sha(source/"TRANSPORT_MANIFEST.json")==record["transport_sha256"],"checkpoint transport binding differs")
    for name in ("edges.jsonl","types.jsonl","type-failures.jsonl"):
        file=source/name
        require(file.is_file() and not file.is_symlink() and sha(file)==record["products"][name],"checkpoint product digest mismatch")
    require((source/"compiler.log").is_file() and not (source/"compiler.log").is_symlink(),"checkpoint raw log unavailable")
    require(record.get("compiler_log_sha256")==sha(source/"compiler.log"),"checkpoint compiler log differs")
    if roots is not None:require(record.get("requested_roots")==[list(x) for x in roots],"checkpoint root request differs")
    out.mkdir()
    shutil.copyfile(source/"compiler.log",out/"compiler.log")
    parsed=parse_log(out/"compiler.log",out,modules if roots is None else roots,roots is not None)
    require(all(parsed[k]==record[k] for k in parsed),"checkpoint independently reparsed compiler output differs")
    seal(out)
    prior=load(previous/"epoch.json")
    result={**record,"checkpoint":"REPARSED_AUTHENTICATED_PRODUCER","producer_epoch":record.get("producer_epoch",prior),
            "transport_sha256":sha(out/"TRANSPORT_MANIFEST.json")}
    return result
