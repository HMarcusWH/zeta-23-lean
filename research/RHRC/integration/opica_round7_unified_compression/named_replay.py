"""Exact named re-elaboration transport, restricted to binder display hygiene.

Raw proof/type DAGs, compiler receipts and closure memberships are never
rewritten. Only comparison of a freshly re-elaborated named provider to its
already qualified anonymous predecessor uses this narrowly scoped transport.
"""
import copy
import re
from .common import digest, require
from ..opica_composition.inventory import expression_hash

def _name_parts(name):
    if name == ["anonymous"]:
        return []
    require(isinstance(name, list) and len(name)==3 and name[0] in ("str","num"),
            "invalid Lean Name encoding")
    return _name_parts(name[1])+[(name[0],name[2])]

def _name_from_parts(parts):
    name=["anonymous"]
    for tag,value in parts:
        name=[tag,name,value]
    return name

def original_expression(expr, module):
    """Transport only the explicit module atom of generated hygienic binders."""
    require(re.fullmatch(r"R8Provider_[0-9a-f]{32}", module), "unexpected named replay module")
    result=copy.deepcopy(expr)
    require(result["format"]=="LEAN_EXPR_DAG_V1","unexpected proof expression codec")
    for node in result["nodes"]:
        if node[0] not in ("lam","forall","let"):
            continue
        parts=_name_parts(node[1])
        values=[v for _,v in parts]
        # Never change constants, universes, free variables, binderInfo or types.
        # The observed Lean tactic-generated Name includes _@._internal and
        # _hygCtx. Match the precise module slot, not arbitrary name substrings.
        if "_@" not in values or "_internal" not in values or "_hygCtx" not in values:
            continue
        matches=[i for i,(tag,value) in enumerate(parts)
                 if tag=="str" and value==module and i>=2
                 and parts[i-2]==("str","_internal") and parts[i-1][0]=="num"
                 and "_hygCtx" in values[i+1:]]
        require(len(matches)<=1,"ambiguous hygienic module transport")
        if matches:
            parts[matches[0]]=("str","OpicaAttempt")
            node[1]=_name_from_parts(parts)
    return result

def original_result(named, declaration):
    require(named["name"]==declaration and declaration.endswith(".result"),"named result identity differs")
    module=declaration.removesuffix(".result")
    result={**named,"name":"OpicaAttempt.result"}
    result["proof_expression"]=original_expression(named["proof_expression"],module)
    # Exact raw type comparison remains mandatory. This is not a cross-epoch
    # type-equivalence rule, and it does not permit changes to proof references.
    return result

def check_named_replay(named, declaration, expected_compiler, expected_proof, expected_type):
    original=original_result(named,declaration)
    require(digest(original)==expected_compiler and
            expression_hash(original["proof_expression"])==expected_proof and
            expression_hash(named["type_expression"])==expected_type,
            "named proof differs beyond reviewed binder hygiene transport")
    return {"schema":"OPICA_NAMED_REPLAY_TRANSPORT_V1",
            "raw_named_result_sha256":digest(named),
            "raw_named_proof_sha256":expression_hash(named["proof_expression"]),
            "transported_original_sha256":digest(original),
            "type_sha256":expected_type}
