"""Bindings to the in-tree OPICA and Encabulator code."""
from pathlib import Path
import sys, json
from fractions import Fraction as Q
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'enc'),str(ROOT.parents[2])]
import proof_graph as pg
from research.RHRC.integration.opica_round6 import constraint_graph as cg
from research.RHRC.ool import opica_composition as ool
from research.RHRC.ffbbp import opica_composition as ff
from research.RHRC.integration.opica_composition.canonical import digest
ZETA='cabedaba3501a3aabae2c39324dec284e6f44c65'
ENC='d82dd20609d5e47e27e48c5f14e6cf6b3fd72994'

def H(x):
    return digest(x,domain="S5_COFINAL_FINITE_EXPERIMENT_V1")

def wire(x):
    return json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n'

def reject(f):
    try:
        f()
    except (ValueError,ArithmeticError):
        return True
    raise AssertionError("an invalid change was accepted")

def plan(coeff,a,b,strict):
    window=[str(a),str(b)]
    return dict(format=pg.GRAPH,target='positive',nodes=[
        dict(id='inertia',goal=dict(kind='spectral-inertia',interval=window,
                                   coefficients=[[[str(x)]] for x in coeff])),
        dict(id='positive',rule='inertia-to-positivity',parents=['inertia'],
             parameters=dict(interval=window,strict=strict))])

