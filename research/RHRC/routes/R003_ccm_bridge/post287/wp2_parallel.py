"""Schedule the frozen WP2 cell producer without changing K3's SOURCE_INPUTS.

Workers compute only. The parent writes a single canonical transcript. The
standalone higher-precision checker must still replay the entire partition.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import time

import wp2_k2_even_transcript as serial

CELLS = tuple(range(1, 16))


def compute(task):
    q, precision, depth, nodes, deadline = task
    serial.C.set_precision(precision)
    serial.ctx.prec = precision
    result = serial.cover_cell(q, depth, nodes, deadline)
    if serial.ctx.prec != precision or result["cell_Q"] != q:
        raise ValueError(f"invalid worker result for cell {q}")
    return result


def ordered_cells(tasks, workers):
    if workers == 1:
        yield from map(compute, tasks)
    else:
        with ProcessPoolExecutor(max_workers=workers,
                                 mp_context=multiprocessing.get_context("spawn")) as pool:
            yield from pool.map(compute, tasks)


def encode(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def collect(directory, cells, initial, precision, deadline):
    rows = []
    for q, data in zip(CELLS, cells, strict=True):
        if (type(data["cell_Q"]) is not int or data["cell_Q"] != q or
                data["accepted_count"] != len(data["intervals"])):
            raise ValueError(f"wrong cell or count at {q}")
        raw = encode(data)
        name = f"cell_{q:02}.json"
        (directory / name).write_bytes(raw)
        row = {"Q": q, "file": name, "sha256": hashlib.sha256(raw).hexdigest(),
               "accepted_count": data["accepted_count"], "unresolved_count": len(data["unresolved"])}
        rows.append(row)
        print(json.dumps(row), flush=True)
    complete = time.monotonic() < deadline and all(
        r["unresolved_count"] == 0 and r["accepted_count"] > 0 for r in rows)
    manifest = {
        "schema": "post287.wp2.k2-m51.arb.v1", "terminal_claim": "RH_OPEN",
        "status": "INTERVAL_EVIDENCE" if complete else "UNRESOLVED",
        "prec_bits": precision, "source_digests": serial.assert_source_unchanged(initial),
        "source_commit": serial.source_commit(),
        "domain": "[1/400, log16] rigorously (final rational above log16)" if complete else "named cells only",
        "backend": "full production fixed-Q matrix and 2nd derivative",
        "arch_correction": "once", "prime_weights": "Lambda(p**j)=log(p)",
        "interval_records": sum(row["accepted_count"] for row in rows),
        "cells": rows, "not_claimed": ["Lean proof", "all-K positivity", "RH"]}
    (directory / "manifest.json").write_bytes(encode(manifest))
    return 0 if complete else 2


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output-dir", type=Path, required=True)
    p.add_argument("--cells", choices=["1-15"], default="1-15")
    p.add_argument("--workers", type=int, choices=range(1, 5), default=2)
    p.add_argument("--precision-bits", type=int, choices=[128], default=128)
    p.add_argument("--max-depth", type=int, default=serial.MAX_DEPTH)
    p.add_argument("--max-nodes", type=int, default=50000)
    p.add_argument("--seconds", type=int, default=18000)
    args = p.parse_args()
    if not 0 <= args.max_depth <= 40 or args.max_nodes <= 0 or args.seconds <= 0:
        p.error("invalid search budget")
    args.output_dir.mkdir(parents=True, exist_ok=True)
    if any(args.output_dir.iterdir()):
        p.error("use an empty output directory")
    initial = serial.source_input_digests()
    workers = min(args.workers, getattr(os, "process_cpu_count", os.cpu_count)() or 1)
    deadline = time.monotonic() + args.seconds
    tasks = [(q, args.precision_bits, args.max_depth, args.max_nodes, deadline) for q in CELLS]
    return collect(args.output_dir, ordered_cells(tasks, workers), initial, args.precision_bits, deadline)


if __name__ == "__main__":
    raise SystemExit(main())
