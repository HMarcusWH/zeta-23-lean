#!/usr/bin/env python3
"""Retain the adapter controls as explicitly synthetic exporter-format graphs."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

REPO = Path('/workspace/scratch/a579a155ea87/zeta-23-lean')
SRC = REPO / 'verification/step4-pr333/r3-s3-followup-20261210'
OUT = Path(__file__).resolve().parent / 'synthetic-controls'
OUT.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location('retained_s3_control_helpers', SRC / 'test_narrow_s3_policy.py')
tests = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tests)
case = tests.NarrowS3Controls
case.setUpClass()
helper = case('test_valid_generic_kernel_root')
adapter = tests.adapter


def retain(label, ids, mutation=None, expected=None, base_policy=None):
    nodes, roots = helper.graph(ids)
    if mutation:
        mutation(nodes)
    directory = OUT / label
    directory.mkdir(exist_ok=True)
    helper.directory = directory
    graph = helper.write_graph(nodes, roots)
    modules = sorted({row['module'] for row in nodes.values()})
    broad = case.gate.audit_graph(graph, roots, modules, 's3-actual', base_policy)
    try:
        narrow = adapter.audit_narrow_graph(case.gate, graph, roots, modules, 's3-actual',
                                            case.policy, case.auth, base_policy)
    except ValueError as error:
        if expected is None or expected not in str(error):
            raise
        outcome = {'outcome':'EXPECTED_NARROW_REJECTION','diagnostic':str(error)}
    else:
        if expected is not None:
            raise RuntimeError('invalid synthetic graph unexpectedly passed: ' + label)
        outcome = {'outcome':'VALID_SYNTHETIC_CONTROL_PASS','narrow_result':narrow}
    return {'label':label,'graph':str(graph),'graph_sha256':adapter.sha(graph),
            'graph_kind':'SYNTHETIC_REAL_EXPORTER_FORMAT','existing_auditor_accepted':True,
            'existing_result':broad,**outcome}


actual = ['R2-01.01','R2-01.02']
def old_row(nodes):
    helper.add_old_row(nodes, tests.ROW)

def wrong_root(nodes):
    nodes[tests.ROW]['value_refs'].remove(tests.KERNEL)
    nodes[tests.STRONG]['value_refs'] = sorted(set(nodes[tests.STRONG]['value_refs']) | {tests.KERNEL})

def wrong_origin(nodes):
    nodes[tests.KERNEL]['module'] = tests.OLD_MODULE

results = [
    retain('valid-actual', actual),
    retain('valid-kernel', ['R2-01.03']),
    retain('valid-all-25', list(case.profiles)),
    retain('forbidden-old-row', actual, old_row, 'S3_NARROW_FORBIDDEN: R2-01.02'),
    retain('wrong-root-required-input', actual, wrong_root, 'S3_NARROW_REQUIRED: R2-01.02',
           {'required_actual_inputs':[tests.KERNEL]}),
    retain('wrong-intermediate-origin', actual, wrong_origin, 'S3_NARROW_INTERMEDIATE_ORIGIN: R2-01.02',
           {'required_actual_inputs':[tests.KERNEL]}),
]
record = {'schema':'S3_NARROW_RETAINED_SYNTHETIC_CONTROLS_V1', 'status':'PASS_THREE_VALID_AND_THREE_REJECTIONS',
          'head':case.head,'adapter_sha256':adapter.sha(SRC/'narrow_s3_policy.py'),
          'policy_sha256':adapter.POLICY_SHA256,'source_authentication_status':case.auth['status'],
          'results':results,'actual_compiler_graph':False,'lean_commands_executed':0,
          'proof_acceptance':False,'independent_supplier_admitted':False}
(OUT/'results.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':record['status'],'valid_controls':3,'intended_rejections':3,
                  'actual_compiler_graph':False,'proof_acceptance':False},indent=2))
