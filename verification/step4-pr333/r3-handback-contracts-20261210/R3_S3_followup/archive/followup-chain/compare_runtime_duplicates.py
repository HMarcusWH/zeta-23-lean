#!/usr/bin/env python3
"""Read-only duplicate-runtime comparison. No removal or hardlink creation."""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import stat
import time

A = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux')
B = Path('/workspace/scratch/3b256b855367/work/lean-4.35.0-linux')
OUT = Path('/workspace/scratch/a579a155ea87/followup-chain/runtime_duplicates.json')

def inventory(root):
    result = {}
    for d, dirs, files in os.walk(root, followlinks=False):
        for n in dirs + files:
            p = Path(d)/n
            s = p.lstat()
            kind = ('file' if stat.S_ISREG(s.st_mode) else 'dir' if stat.S_ISDIR(s.st_mode)
                    else 'symlink' if stat.S_ISLNK(s.st_mode) else 'other')
            result[str(p.relative_to(root))] = (s, kind)
    return result

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        while chunk := f.read(4*1024*1024):
            h.update(chunk)
    return h.hexdigest()

started = time.monotonic()
aa, bb = inventory(A), inventory(B)
rows = hashlib.sha256()
different_content, different_modes, different_ownership = [], [], []
different_types, different_symlinks, different_sizes, different_blocks = [], [], [], []
same_inode, identical_separate = [], []
eligible = {}
mtime_count = 0
unique_b_inodes = Counter((s.st_dev, s.st_ino) for s,k in bb.values() if k == 'file')
for index, p in enumerate(sorted(set(aa)&set(bb))):
    sa, ka = aa[p]
    sb, kb = bb[p]
    if ka != kb:
        different_types.append({'path':p, 'a':ka, 'b':kb})
        continue
    if stat.S_IMODE(sa.st_mode) != stat.S_IMODE(sb.st_mode):
        different_modes.append({'path':p, 'a':oct(stat.S_IMODE(sa.st_mode)), 'b':oct(stat.S_IMODE(sb.st_mode))})
    if (sa.st_uid,sa.st_gid) != (sb.st_uid,sb.st_gid):
        different_ownership.append({'path':p, 'a':[sa.st_uid,sa.st_gid], 'b':[sb.st_uid,sb.st_gid]})
    if sa.st_mtime_ns != sb.st_mtime_ns:
        mtime_count += 1
    if ka == 'symlink':
        ta, tb = os.readlink(A/p), os.readlink(B/p)
        if ta != tb:
            different_symlinks.append({'path':p,'a':ta,'b':tb})
        rows.update(json.dumps([p,ka,ta,tb],separators=(',',':')).encode()+b'\n')
    if ka != 'file':
        continue
    if sa.st_size != sb.st_size:
        different_sizes.append({'path':p,'a':sa.st_size,'b':sb.st_size})
        continue
    if (sa.st_dev,sa.st_ino) == (sb.st_dev,sb.st_ino):
        same_inode.append(p)
        rows.update(json.dumps([p,ka,'same_inode'],separators=(',',':')).encode()+b'\n')
        continue
    ha, hb = digest(A/p), digest(B/p)
    rows.update(json.dumps([p,ka,sa.st_size,ha,hb],separators=(',',':')).encode()+b'\n')
    if ha != hb:
        different_content.append({'path':p,'a':ha,'b':hb})
        continue
    identical_separate.append(p)
    if sa.st_blocks != sb.st_blocks:
        different_blocks.append({'path':p,'a':sa.st_blocks*512,'b':sb.st_blocks*512})
    if (sa.st_dev == sb.st_dev and stat.S_IMODE(sa.st_mode) == stat.S_IMODE(sb.st_mode)
            and (sa.st_uid,sa.st_gid) == (sb.st_uid,sb.st_gid)
            and unique_b_inodes[(sb.st_dev,sb.st_ino)] == sb.st_nlink):
        eligible[(sb.st_dev,sb.st_ino)] = sb
    if index and index % 3000 == 0:
        print(json.dumps({'progress_entries':index,'elapsed_seconds':round(time.monotonic()-started,1)}),flush=True)

out = {
    'schema':'READ_ONLY_RUNTIME_DUPLICATE_AUDIT_V1',
    'observed_at_utc':datetime.now(timezone.utc).isoformat(),
    'canonical_root':str(A),'other_root':str(B),
    'canonical_counts':dict(Counter(k for s,k in aa.values())),
    'other_counts':dict(Counter(k for s,k in bb.values())),
    'only_canonical_paths':sorted(set(aa)-set(bb)), 'only_other_paths':sorted(set(bb)-set(aa)),
    'different_content':different_content,'different_modes':different_modes,
    'different_ownership':different_ownership,'different_types':different_types,
    'different_symlinks':different_symlinks,'different_sizes':different_sizes,
    'different_file_allocation':different_blocks,
    'mtime_different_entry_count':mtime_count,
    'same_inode_file_count':len(same_inode),'identical_separate_inode_file_count':len(identical_separate),
    'other_file_nlink_distribution':dict(Counter(s.st_nlink for s,k in bb.values() if k=='file')),
    'canonical_logical_file_bytes':sum(s.st_size for s,k in aa.values() if k=='file'),
    'other_logical_file_bytes':sum(s.st_size for s,k in bb.values() if k=='file'),
    'canonical_allocated_file_bytes':sum(s.st_blocks*512 for s,k in aa.values() if k=='file'),
    'other_allocated_file_bytes':sum(s.st_blocks*512 for s,k in bb.values() if k=='file'),
    'potentially_reclaimable_regular_file_inode_count':len(eligible),
    'potentially_reclaimable_logical_file_bytes':sum(s.st_size for s in eligible.values()),
    'potentially_reclaimable_allocated_file_bytes':sum(s.st_blocks*512 for s in eligible.values()),
    'comparison_record_digest_sha256':rows.hexdigest(),
    'elapsed_seconds':time.monotonic()-started,
    'mutations':False,
    'limitations':[
        'Allocated bytes are st_blocks times 512 on eligible distinct single-owner inodes; no deletion was performed.',
        'Filesystem metadata and any shared extents are not included in this counter; actual df recovery can differ.',
        'No permissions, content, inode links, or borrowed files were changed.',
        'Equal content does not authorize removal of a runtime being used by another process.'
    ]
}
OUT.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in out.items() if not isinstance(v,(dict,list))},indent=2),flush=True)
