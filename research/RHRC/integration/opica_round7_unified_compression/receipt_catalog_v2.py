"""Authenticated, additive correction to five malformed V10 archive metadata pins.

The sealed RECEIPTS.json, artifact IDs, raw ZIP digests, and producer receipts
are immutable. No producer tree normalization is allowed.
"""
import copy
import re
from .common import HERE, load, require

HISTORICAL_HEAD = "75c200a9c90f96c5b67e468afd1d8a3afeda4188"
BAD_TREE = "407055394277264c2a804ba42c2413fc375acea87"
ACTUAL_TREE = "407055394277264c2a804ba42c2413fc375cea87"
CORRECTIONS = {
    15194282604: "strict-source",
    15195251646: "strict-perron",
    15196831260: "strict-native",
    15209561208: "strict-arithmetic",
    15210322254: "strict-checker",
}

def effective_catalog(raw=None):
    original = load(HERE / "RECEIPTS.json") if raw is None else raw
    catalog = copy.deepcopy(original)
    require(catalog["schema"] == "OPICA_R7_RECEIPT_INTAKE_V1", "historical catalog schema differs")
    seen = set()
    for spec in catalog["artifacts"]:
        i = spec["id"]
        require(type(i) is int and i not in seen, "duplicate historical artifact")
        seen.add(i)
        if i in CORRECTIONS:
            require(spec["kind"] == CORRECTIONS[i] and spec["head"] == HISTORICAL_HEAD
                    and spec["run"] == 45992350728 and spec["attempt"] == 1
                    and spec["tree"] == BAD_TREE, "historical correction precondition differs")
            spec["tree"] = ACTUAL_TREE
        require(all(re.fullmatch(r"[0-9a-f]{40}", spec[k]) for k in ("head", "tree"))
                and re.fullmatch(r"[0-9a-f]{64}", spec["sha256"]), "invalid pinned historical object ID")
    require(set(CORRECTIONS) <= seen, "missing corrected historical receipt")
    return catalog
