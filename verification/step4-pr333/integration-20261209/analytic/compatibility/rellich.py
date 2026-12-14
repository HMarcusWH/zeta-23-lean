"""Authenticated Lean-4.35 transport for the Family003 external sources.

Retain the upstream checkout, its original patch/index tree, configuration and
receipt. Compile separate trees for two Rellich API edits, three explicit
OAI singletons, the finite RowCaps/CuspHeight/SeedHeight/ConjugateCuspProfiles
coordinate families, two CompactEnergyFamilies indicator arguments and the
eight exact QuasiMeasurePreserving alias-consumer repairs and thirteen further
modules with contextually demonstrated singleton parser repairs. The arithmetic
hypotheses and dependency pins are unchanged.
"""
import copy
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
MODULE = "RellichKondrachov.MeasureTheory.Function.LpSpace.Restrict"
SOURCE = "RellichKondrachov/MeasureTheory/Function/LpSpace/Restrict.lean"
REVISION = "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23"
BEFORE_TREE = "bfcc493ea4ec5071682badfba06ea30c0f40c2eb"
RESTRICT_TREE = "a780227cda98b7cd9fd3cde2ae50677014700aab"
AFTER_TREE = "95addedbe836dd5acd91e12237a295417a72db78"
SMOOTHING = "RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Smoothing"
MANIFEST_SHA256 = "1d183b2cda533d312da16a64a9816ce0c59e6c5bb841a13fbc9ec50c9dc723b3"
BEFORE_BLOB = "5d1561eda43a34a2e94485162972c0ad6a92a0c1"
AFTER_BLOB = "e52ca377ed6b7e5eee69f597e13e8bf3956573ac"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
FREQUENCY = "OAI.NumberTheory.DirichletL.CubicSieve.FrequencyBlocks"
FREQUENCY_MANIFEST = "frequency-blocks-manifest.json"
FREQUENCY_SHA256 = "61086023970dc148d982ee266614cf8c489837e7fcffc923f31d87e1fc106a57"
GLOBAL_ENCODING = "OAI.NumberTheory.DirichletL.CubicSieve.GlobalEncoding"
GLOBAL_ENCODING_MANIFEST = "global-encoding-manifest.json"
GLOBAL_ENCODING_SHA256 = "6403bdb690c1fed113b1614ff8e2bfd2432779f2a0488744a8def58b13a73e6f"
ROW_CAPS = "OAI.NumberTheory.DirichletL.CubicSieve.RowCaps"
ROW_CAPS_MANIFEST = "row-caps-manifest.json"
ROW_CAPS_SHA256 = "44a7afadb151e4b7dff55d9eec1ac0a584289e1f6d4719169be1567d51ed568a"
SMOOTH_TESTS = "OAI.NumberTheory.DirichletL.Eisenstein.SmoothTests"
SMOOTH_TESTS_MANIFEST = "smooth-tests-manifest.json"
SMOOTH_TESTS_SHA256 = "06bdd0a3bdcec43b832940d3dc9f7678be03048c321360e94181e3eec3a5073b"
CUSP_HEIGHT = "OAI.NumberTheory.DirichletL.Eisenstein.CuspHeight"
CUSP_HEIGHT_MANIFEST = "cusp-height-manifest.json"
CUSP_HEIGHT_SHA256 = "fe0cce6062a25f3b045431d0bde3ef63739cdce6fb091bb4459992de202a9403"
COMPACT_ENERGY = "OAI.NumberTheory.DirichletL.Eisenstein.CompactEnergyFamilies"
COMPACT_ENERGY_MANIFEST = "compact-energy-families-manifest.json"
COMPACT_ENERGY_SHA256 = "c12216dec73c28edbd0a4f4662200e764b4967f9f227d3102e7189bc4d580c44"
SEED_HEIGHT = "OAI.NumberTheory.DirichletL.Eisenstein.SeedHeight"
SEED_HEIGHT_MANIFEST = "seed-height-manifest.json"
SEED_HEIGHT_SHA256 = "9ac737b5039ac331972077ef2b6e8b5a619efa4f224900faee7fccc3ccf53ddc"
CONJUGATE_CUSP = "OAI.NumberTheory.DirichletL.Eisenstein.ConjugateCuspProfiles"
CONJUGATE_CUSP_MANIFEST = "conjugate-cusp-profiles-manifest.json"
CONJUGATE_CUSP_SHA256 = "9d079b5f64d22c25891af233aef4f729ecde9fde895eb74d0de0caa8ec4dc4c6"
COORDINATE_EDITS = {
    SEED_HEIGHT: (
        ("(contDiff_apply ℝ ℝ 2)", "(contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3))"),
        ("(contDiff_apply ℝ ℂ j)", "(contDiff_apply ℝ (fun _ : Fin 2 => ℂ) j)"),
    ),
    CONJUGATE_CUSP: (
        ("(contDiff_apply ℝ ℝ 2)", "(contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3))"),
    ),
}
KUBOTA_CHARACTER = "OAI.NumberTheory.DirichletL.Reciprocity.KubotaCharacter"
KUBOTA_CHARACTER_MANIFEST = "kubota-character-manifest.json"
KUBOTA_CHARACTER_SHA256 = "15e0f6ac4031b8090acdeaf02404300168db092e8f4dd8c36a5cf12e9bf77d02"
QUASI_CONSUMERS_MANIFEST = "quasi-measure-preserving-consumers-manifest.json"
QUASI_CONSUMERS_SHA256 = "07289551f7c14893d9416aefe7bcc526894e1623c0ea35350ba894faef514584"
V9_INVENTORY_SHA256 = "6868570249e16d3818f185dadfd2f0283a90bf79419d5b96c8458dbd55ef7474"
QUASI_EDITS = {'OAI.NumberTheory.DirichletL.Reciprocity.KubotaCharacter': (('hcompact.measurable',
                                                              'MeasureTheory.QuasiMeasurePreserving.measurable '
                                                              'hcompact',
                                                              1),
                                                             ('hcompact.absolutelyContinuous',
                                                              '(MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous '
                                                              'hcompact)',
                                                              1)),
 'OAI.NumberTheory.DirichletL.Eisenstein.ArbitraryCuspPullback': (('hcompact.measurable',
                                                                   'MeasureTheory.QuasiMeasurePreserving.measurable '
                                                                   'hcompact',
                                                                   1),
                                                                  ('hcompact.absolutelyContinuous',
                                                                   '(MeasureTheory.QuasiMeasurePreserving.absolutelyContinuous '
                                                                   'hcompact)',
                                                                   1),
                                                                  ('himage.comp',
                                                                   'MeasureTheory.QuasiMeasurePreserving.comp '
                                                                   'himage',
                                                                   1),
                                                                  ('(arbitraryCusp_quasiMeasurePreserving '
                                                                   'M a b ha).ae_eq_comp',
                                                                   'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                                   '(arbitraryCusp_quasiMeasurePreserving '
                                                                   'M a b ha)',
                                                                   2)),
 'OAI.NumberTheory.DirichletL.Eisenstein.CorrespondencePullback': (('(integralCoverMap_quasiMeasurePreserving '
                                                                    'hJK\n'
                                                                    '      '
                                                                    'globalKubotaKernel_le_levelThree).ae_eq_comp',
                                                                    'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                                    '(integralCoverMap_quasiMeasurePreserving '
                                                                    'hJK\n'
                                                                    '      '
                                                                    'globalKubotaKernel_le_levelThree)',
                                                                    1),),
 'OAI.NumberTheory.DirichletL.Eisenstein.CubeEigenrelation': (('(integralCoverMap_quasiMeasurePreserving '
                                                               'hJK '
                                                               'globalKubotaKernel_le_levelThree).ae_eq_comp',
                                                               'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                               '(integralCoverMap_quasiMeasurePreserving '
                                                               'hJK globalKubotaKernel_le_levelThree)',
                                                               1),),
 'OAI.NumberTheory.DirichletL.Eisenstein.PrimePowerGaussSums': (('(kernelCuspHeight_quasiMeasurePreserving '
                                                                 'a b ha).ae_eq_comp',
                                                                 'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                                 '(kernelCuspHeight_quasiMeasurePreserving '
                                                                 'a b ha)',
                                                                 4),),
 'OAI.NumberTheory.DirichletL.Eisenstein.PrimeRecurrence': (('(integralProjection_quasiMeasurePreserving H '
                                                             'hH).ae_eq_comp',
                                                             'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                             '(integralProjection_quasiMeasurePreserving H '
                                                             'hH)',
                                                             1),),
 'OAI.NumberTheory.DirichletL.Eisenstein.ResidualFourierBounds': (('(kernelCuspHeight_quasiMeasurePreserving '
                                                                   'a b ha).ae_eq_comp',
                                                                   'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                                   '(kernelCuspHeight_quasiMeasurePreserving '
                                                                   'a b ha)',
                                                                   2),),
 'OAI.NumberTheory.DirichletL.Eisenstein.ResidualFourierExpansion': (('kernelProjection_quasiMeasurePreserving.ae_eq_comp',
                                                                      'MeasureTheory.QuasiMeasurePreserving.ae_eq_comp '
                                                                      'kernelProjection_quasiMeasurePreserving',
                                                                      2),)}
QUASI_CONSUMERS = tuple(sorted(set(QUASI_EDITS) - {KUBOTA_CHARACTER}))
SINGLETON_CONTINUATION_MANIFEST = "singleton-continuation-manifest.json"
SINGLETON_CONTINUATION_SHA256 = "ef583476d8904a2726fa27edb9ff361dfe96d72b0dea4d9703818d36c5ee764a"
SINGLETON_CONTINUATION_EDITS = {'OAI.NumberTheory.DirichletL.Descent.ActualSecondEnergy': (('Ideal.span {jLabel p x.cube.support\n'
                                                             '      (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit}',
                                                             'Ideal.span (Singleton.singleton (jLabel p '
                                                             'x.cube.support\n'
                                                             '      (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit) : Set _)',
                                                             1),
                                                            ('Ideal.span {b0Label p x.cube.support\n'
                                                             '      (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit}',
                                                             'Ideal.span (Singleton.singleton (b0Label p '
                                                             'x.cube.support\n'
                                                             '      (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit) : Set _)',
                                                             1)),
 'OAI.NumberTheory.DirichletL.Descent.CanonicalChildSupport': (('Ideal.span {jLabel p x.cube.support\n'
                                                                '    (fun i=>x.cube.leftExponent '
                                                                'i+x.cube.rightExponent i) x.cube.leftBit '
                                                                'x.cube.rightBit}',
                                                                'Ideal.span (Singleton.singleton (jLabel p '
                                                                'x.cube.support\n'
                                                                '    (fun i=>x.cube.leftExponent '
                                                                'i+x.cube.rightExponent i) x.cube.leftBit '
                                                                'x.cube.rightBit) : Set _)',
                                                                1),),
 'OAI.NumberTheory.DirichletL.Descent.SecondAdmissible': (('Ideal.span {b0Label p x.cube.support\n'
                                                           '      (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit}',
                                                           'Ideal.span (Singleton.singleton (b0Label p '
                                                           'x.cube.support\n'
                                                           '      (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit) : Set _)',
                                                           2),),
 'OAI.NumberTheory.DirichletL.Descent.SecondCanonicalChild': (('Ideal.span {b0Label p x.cube.support\n'
                                                               '      (fun i => x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit}',
                                                               'Ideal.span (Singleton.singleton (b0Label p '
                                                               'x.cube.support\n'
                                                               '      (fun i => x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit) : Set _)',
                                                               1),
                                                              ('Ideal.span {jLabel p x.cube.support\n'
                                                               '      (fun i => x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit}',
                                                               'Ideal.span (Singleton.singleton (jLabel p '
                                                               'x.cube.support\n'
                                                               '      (fun i => x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit) : Set _)',
                                                               1)),
 'OAI.NumberTheory.DirichletL.Descent.SecondCellParameters': (('Ideal.span {jLabel p x.cube.support\n'
                                                               '      (fun i=>x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit}',
                                                               'Ideal.span (Singleton.singleton (jLabel p '
                                                               'x.cube.support\n'
                                                               '      (fun i=>x.cube.leftExponent '
                                                               'i+x.cube.rightExponent i) x.cube.leftBit '
                                                               'x.cube.rightBit) : Set _)',
                                                               1),),
 'OAI.NumberTheory.DirichletL.Descent.SecondPuncture': (('Ideal.span {b0Label p x.cube.support\n'
                                                         '    (fun i => x.cube.leftExponent '
                                                         'i+x.cube.rightExponent i) x.cube.leftBit '
                                                         'x.cube.rightBit}',
                                                         'Ideal.span (Singleton.singleton (b0Label p '
                                                         'x.cube.support\n'
                                                         '    (fun i => x.cube.leftExponent '
                                                         'i+x.cube.rightExponent i) x.cube.leftBit '
                                                         'x.cube.rightBit) : Set _)',
                                                         1),
                                                        ('Ideal.span {b0Label p x.cube.support (fun i => '
                                                         'x.cube.leftExponent i+x.cube.rightExponent i)\n'
                                                         '        x.cube.leftBit x.cube.rightBit}',
                                                         'Ideal.span (Singleton.singleton (b0Label p '
                                                         'x.cube.support (fun i => x.cube.leftExponent '
                                                         'i+x.cube.rightExponent i)\n'
                                                         '        x.cube.leftBit x.cube.rightBit) : Set _)',
                                                         1)),
 'OAI.NumberTheory.DirichletL.Descent.SecondSharpPuncture': (('Ideal.span {b0Label p x.cube.support (fun i '
                                                              '=> x.cube.leftExponent '
                                                              'i+x.cube.rightExponent i)\n'
                                                              '        x.cube.leftBit x.cube.rightBit}',
                                                              'Ideal.span (Singleton.singleton (b0Label p '
                                                              'x.cube.support (fun i => '
                                                              'x.cube.leftExponent i+x.cube.rightExponent '
                                                              'i)\n'
                                                              '        x.cube.leftBit x.cube.rightBit) : '
                                                              'Set _)',
                                                              1),
                                                             ('Ideal.span {b0Label p x.cube.support\n'
                                                              '    (fun i => x.cube.leftExponent '
                                                              'i+x.cube.rightExponent i) x.cube.leftBit '
                                                              'x.cube.rightBit}',
                                                              'Ideal.span (Singleton.singleton (b0Label p '
                                                              'x.cube.support\n'
                                                              '    (fun i => x.cube.leftExponent '
                                                              'i+x.cube.rightExponent i) x.cube.leftBit '
                                                              'x.cube.rightBit) : Set _)',
                                                              1)),
 'OAI.NumberTheory.DirichletL.Descent.SecondSquarefree': (('Ideal.span {jLabel p x.cube.support\n'
                                                           '    (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit}',
                                                           'Ideal.span (Singleton.singleton (jLabel p '
                                                           'x.cube.support\n'
                                                           '    (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit) : Set _)',
                                                           1),
                                                          ('Ideal.span {(∏ i ∈ x.firstCommon,p i)*jLabel p '
                                                           'x.cube.support\n'
                                                           '      (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit}',
                                                           'Ideal.span (Singleton.singleton ((∏ i ∈ '
                                                           'x.firstCommon,p i)*jLabel p x.cube.support\n'
                                                           '      (fun i => x.cube.leftExponent '
                                                           'i+x.cube.rightExponent i) x.cube.leftBit '
                                                           'x.cube.rightBit) : Set _)',
                                                           1)),
 'OAI.NumberTheory.DirichletL.Descent.SecondTripleBounds': (('Ideal.span {b0Label p x.cube.support\n'
                                                             '    (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit}',
                                                             'Ideal.span (Singleton.singleton (b0Label p '
                                                             'x.cube.support\n'
                                                             '    (fun i => x.cube.leftExponent '
                                                             'i+x.cube.rightExponent i) x.cube.leftBit '
                                                             'x.cube.rightBit) : Set _)',
                                                             1),),
 'OAI.NumberTheory.DirichletL.Energy.FirstRightAdmission': (('Ideal.span {primeSubsetGenerator (fun P : '
                                                             'CommonIndex D C => P.val)\n'
                                                             '          (swapSubset C D E)*activeConductor '
                                                             'D C}',
                                                             'Ideal.span (Singleton.singleton '
                                                             '(primeSubsetGenerator (fun P : CommonIndex D '
                                                             'C => P.val)\n'
                                                             '          (swapSubset C D E)*activeConductor '
                                                             'D C) : Set _)',
                                                             2),),
 'OAI.NumberTheory.DirichletL.Moments.FirstMixedRightTransport': (('Ideal.span {primeSubsetGenerator (fun '
                                                                   'P : CommonIndex D C=>P.val)\n'
                                                                   '      (swapSubset C D '
                                                                   'E)*activeConductor D C}',
                                                                   'Ideal.span (Singleton.singleton '
                                                                   '(primeSubsetGenerator (fun P : '
                                                                   'CommonIndex D C=>P.val)\n'
                                                                   '      (swapSubset C D '
                                                                   'E)*activeConductor D C) : Set _)',
                                                                   1),
                                                                  ('Ideal.span {primeSubsetGenerator (fun '
                                                                   'P : CommonIndex D C=>P.val)\n'
                                                                   '        (swapSubset C D '
                                                                   'E)*activeConductor D C}',
                                                                   'Ideal.span (Singleton.singleton '
                                                                   '(primeSubsetGenerator (fun P : '
                                                                   'CommonIndex D C=>P.val)\n'
                                                                   '        (swapSubset C D '
                                                                   'E)*activeConductor D C) : Set _)',
                                                                   1)),
 'OAI.NumberTheory.DirichletL.RowCompletion.BranchDecoding': (('Ideal.span {freePrimaryPrime (data q m hm '
                                                               'rows R F hF hrows v J).movingIdeal\n'
                                                               '        '
                                                               '(CanonicalCoefficientClass.fixedBaseConductor '
                                                               'q*Ideal.span {(72:Eis)}) P.val}',
                                                               'Ideal.span (Singleton.singleton '
                                                               '(freePrimaryPrime (data q m hm rows R F hF '
                                                               'hrows v J).movingIdeal\n'
                                                               '        '
                                                               '(CanonicalCoefficientClass.fixedBaseConductor '
                                                               'q*Ideal.span {(72:Eis)}) P.val) : Set _)',
                                                               1),),
 'OAI.NumberTheory.DirichletL.RowCompletion.ReflectedFibers': (('Ideal.span {freePrimaryPrime (data q m hm '
                                                                'rows R F hF hrows v J).movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P.val}',
                                                                'Ideal.span (Singleton.singleton '
                                                                '(freePrimaryPrime (data q m hm rows R F '
                                                                'hF hrows v J).movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P.val) : Set _)',
                                                                2),
                                                               ('Ideal.span {freePrimaryPrime '
                                                                'D.movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P}',
                                                                'Ideal.span (Singleton.singleton '
                                                                '(freePrimaryPrime D.movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P) : Set _)',
                                                                1),
                                                               ('Ideal.span {freePrimaryPrime '
                                                                'D.movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P.val}',
                                                                'Ideal.span (Singleton.singleton '
                                                                '(freePrimaryPrime D.movingIdeal\n'
                                                                '        '
                                                                '(CanonicalCoefficientClass.fixedBaseConductor '
                                                                'q*Ideal.span {(72:Eis)}) P.val) : Set _)',
                                                                1))}
SINGLETON_HEADER_REFINEMENTS = {
    "OAI.NumberTheory.DirichletL.Moments.FirstMixedRightTransport":
        ("swapped_modulus_factor", "right_modulus"),
}
DECLARATION_HEADER = (r"^(?:(?:private|noncomputable)\s+)*"
                      r"(?:def|lemma|theorem|abbrev|instance|structure|class)\s+.*?(?=\s*(?::=|where\b))")
OAI_STAGE = ".family003/oai-lean435"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args])


def manifest():
    data = (HERE / "rellich-manifest.json").read_bytes()
    value = json.loads(data)
    require(digest(data) == MANIFEST_SHA256 and value["schema"] == "STEP4_RELLICH_COMPACT_COMPATIBILITY_V2"
            and value["restrict_only_tree"] == RESTRICT_TREE
            and value["original_revision"] == REVISION
            and value["original_patched_tree"] == BEFORE_TREE and value["effective_tree"] == AFTER_TREE
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["original_sources_changed"] is False
            and value["original_upstream_manifest_changed"] is False
            and value["proof_acceptance"] is False, "Rellich compatibility scope/epoch changed")
    require(digest((HERE / "RellichRestrict.patch").read_bytes()) == value["patch_sha256"], "Rellich patch changed")
    require([(r["module"], r["path"], r["replacement"]["count"]) for r in value["rows"]] ==
            [(MODULE, SOURCE, 3), (SMOOTHING, SMOOTHING.replace(".", "/") + ".lean", 2)],
            "Rellich compatibility population changed")
    row = value["rows"][0]
    require(row["path"] == SOURCE and row["module"] == MODULE
            and row["before_git_blob"] == BEFORE_BLOB and row["after_git_blob"] == AFTER_BLOB,
            "unreviewed Rellich compatibility source")
    return data, value


def transform(data, value, index=0):
    row = value["rows"][index]
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"], "wrong Rellich source preimage")
    replacement = row["replacement"]
    require(data.decode().count(replacement["before"]) == replacement["count"],
            "Rellich API application count differs")
    after = data.decode().replace(replacement["before"], replacement["after"]).encode()
    require(blob(after) == row["after_git_blob"] and digest(after) == row["after_sha256"], "wrong Rellich source postimage")
    return after


def effective_inventory(record, value):
    dependency = record["dependencies"]["rellich-kondrachov"]
    require(dependency["revision"] == REVISION and dependency["patched_tree"] == BEFORE_TREE
            and dependency["patch_sha256"] == value["original_patch_sha256"], "wrong original upstream receipt")
    sources = copy.deepcopy(record["source_sha256"])
    for row in value["rows"]:
        require(sources.get(row["module"]) == row["before_sha256"], "Rellich preimage missing from inventory")
        sources[row["module"]] = row["after_sha256"]
    return sources


def original(root, value):
    require(git(root, "rev-parse", "HEAD").decode().strip() == REVISION
            and git(root, "write-tree").decode().strip() == BEFORE_TREE, "original upstream identity changed")
    # Check every tracked file, including those outside the imported 15-module cone.
    subprocess.run(["git", "-C", str(root), "diff-files", "--quiet"], check=True)
    for row in value["rows"]:
        require(digest((root / row["path"]).read_bytes()) == row["before_sha256"], "original upstream source changed")


def effective_configuration(config, stage, effective):
    old = 'srcDir = ".family003/rellich-kondrachov"'
    new = 'srcDir = "' + effective.relative_to(stage).as_posix() + '"'
    text = config.read_text()
    require(text.count(old) == 1, "original Rellich Lake mapping missing or repeated")
    return text.replace(old, new).encode()


def frequency_manifest():
    data = (HERE / FREQUENCY_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == FREQUENCY_SHA256 and value["schema"] == "STEP4_FREQUENCY_BLOCKS_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == FREQUENCY and value["path"] == FREQUENCY.replace(".", "/") + ".lean"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "FrequencyBlocks compatibility manifest changed")
    return value


def global_encoding_manifest():
    data = (HERE / GLOBAL_ENCODING_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == GLOBAL_ENCODING_SHA256 and value["schema"] == "STEP4_GLOBAL_ENCODING_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == GLOBAL_ENCODING and value["path"] == GLOBAL_ENCODING.replace(".", "/") + ".lean"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "GlobalEncoding compatibility manifest changed")
    return value


def row_caps_manifest():
    data = (HERE / ROW_CAPS_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == ROW_CAPS_SHA256 and value["schema"] == "STEP4_ROW_CAPS_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == ROW_CAPS and value["path"] == ROW_CAPS.replace(".", "/") + ".lean"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "RowCaps compatibility manifest changed")
    return value


def smooth_tests_manifest():
    data = (HERE / SMOOTH_TESTS_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == SMOOTH_TESTS_SHA256 and value["schema"] == "STEP4_SMOOTH_TESTS_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == SMOOTH_TESTS and value["path"] == SMOOTH_TESTS.replace(".", "/") + ".lean"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "SmoothTests compatibility manifest changed")
    return value


def coordinate_transform(data, row):
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong RowCaps source preimage")
    edit = row["replacement"]
    before, after = edit["before"], edit["after"]
    parts = data.decode().split(before)
    require(len(parts) == 5 and all(part.startswith(str(i) + ")") for part, i in
            zip(parts[1:], edit["indices"], strict=True)), "unexpected RowCaps coordinates")
    result = after.join(parts).encode()
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong RowCaps source postimage")
    return result


def cusp_height_manifest():
    data = (HERE / CUSP_HEIGHT_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == CUSP_HEIGHT_SHA256 and value["schema"] == "STEP4_CUSP_HEIGHT_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == CUSP_HEIGHT and value["path"] == CUSP_HEIGHT.replace(".", "/") + ".lean"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "CuspHeight compatibility manifest changed")
    return value


def cusp_height_transform(data, row):
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong CuspHeight source preimage")
    edit = row["replacement"]
    before, after = edit["before"].encode(), edit["after"].encode()
    require(edit["count"] == data.count(before) == 1, "unexpected CuspHeight coordinate count")
    result = data.replace(before, after)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong CuspHeight source postimage")
    return result


def compact_energy_manifest():
    data = (HERE / COMPACT_ENERGY_MANIFEST).read_bytes()
    value = json.loads(data)
    require(digest(data) == COMPACT_ENERGY_SHA256
            and value["schema"] == "STEP4_COMPACT_ENERGY_FAMILIES_COMPATIBILITY_V1"
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == COMPACT_ENERGY and value["path"] == COMPACT_ENERGY.replace(".", "/") + ".lean"
            and value["parent_effective_source_schema"] == "STEP4_FAMILY003_EFFECTIVE_SOURCE_V7"
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False,
            "CompactEnergyFamilies compatibility manifest changed")
    return value


def compact_energy_transform(data, row):
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong CompactEnergyFamilies source preimage")
    edit = row["replacement"]
    before, after = edit["before"].encode(), edit["after"].encode()
    require(edit["count"] == data.count(before) == 2, "unexpected CompactEnergyFamilies indicator count")
    result = data.replace(before, after)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong CompactEnergyFamilies source postimage")
    return result


def coordinate_family_manifest(name, expected_hash, module, schema, header_count):
    data = (HERE / name).read_bytes()
    value = json.loads(data)
    require(digest(data) == expected_hash and value["schema"] == schema
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["module"] == module and value["path"] == module.replace(".", "/") + ".lean"
            and value["parent_effective_source_schema"] == "STEP4_FAMILY003_EFFECTIVE_SOURCE_V8"
            and value["declaration_headers_unchanged"] == header_count
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False
            and value["canonical_admission"] is False,
            "Family003 coordinate compatibility manifest changed: " + module)
    return value


def seed_height_manifest():
    return coordinate_family_manifest(SEED_HEIGHT_MANIFEST, SEED_HEIGHT_SHA256, SEED_HEIGHT,
                                      "STEP4_SEED_HEIGHT_COMPATIBILITY_V1", 50)


def conjugate_cusp_manifest():
    return coordinate_family_manifest(CONJUGATE_CUSP_MANIFEST, CONJUGATE_CUSP_SHA256, CONJUGATE_CUSP,
                                      "STEP4_CONJUGATE_CUSP_PROFILES_COMPATIBILITY_V1", 42)


def declaration_headers(data):
    return re.findall(DECLARATION_HEADER, data.decode(), re.M | re.S)


def quasi_manifest(name, expected_hash, schema):
    data = (HERE / name).read_bytes()
    value = json.loads(data)
    require(digest(data) == expected_hash and value["schema"] == schema
            and value["compiler"] == "leanprover/lean4:v4.35.0" and value["mathlib_commit"] == MATHLIB
            and value["parent_effective_source_schema"] == "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9"
            and value["parent_effective_inventory_sha256"] == V9_INVENTORY_SHA256
            and value["original_sources_changed"] is False and value["proof_acceptance"] is False
            and value["canonical_admission"] is False,
            "Family003 quasi-measure-preserving manifest changed: " + name)
    return value


def kubota_character_manifest():
    value = quasi_manifest(KUBOTA_CHARACTER_MANIFEST, KUBOTA_CHARACTER_SHA256,
                           "STEP4_KUBOTA_CHARACTER_COMPATIBILITY_V1")
    require(value["module"] == KUBOTA_CHARACTER
            and value["path"] == KUBOTA_CHARACTER.replace(".", "/") + ".lean"
            and value["declaration_headers_unchanged"] == 66,
            "KubotaCharacter compatibility population changed")
    return value


def quasi_consumers_manifest():
    value = quasi_manifest(QUASI_CONSUMERS_MANIFEST, QUASI_CONSUMERS_SHA256,
                           "STEP4_QUASI_MEASURE_PRESERVING_CONSUMERS_COMPATIBILITY_V1")
    require([row["module"] for row in value["rows"]] == list(QUASI_CONSUMERS)
            and all(row["path"] == row["module"].replace(".", "/") + ".lean" for row in value["rows"]),
            "QuasiMeasurePreserving compatibility consumer population changed")
    return value


def singleton_continuation_manifest():
    value = quasi_manifest(SINGLETON_CONTINUATION_MANIFEST, SINGLETON_CONTINUATION_SHA256,
                           "STEP4_SINGLETON_CONTINUATION_COMPATIBILITY_V1")
    require([row["module"] for row in value["rows"]] == sorted(SINGLETON_CONTINUATION_EDITS)
            and all(row["path"] == row["module"].replace(".", "/") + ".lean" for row in value["rows"]),
            "singleton continuation compatibility population changed")
    return value


def singleton_continuation_transform(data, row):
    module = row["module"]
    require(module in SINGLETON_CONTINUATION_EDITS, "unreviewed singleton continuation module")
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong singleton continuation source preimage: " + module)
    edits = [{"before": before, "after": after, "count": count}
             for before, after, count in SINGLETON_CONTINUATION_EDITS[module]]
    require(row["replacements"] == edits, "singleton continuation edit scope differs: " + module)
    headers = declaration_headers(data)
    require(len(headers) == row["declaration_header_count"]
            and digest(record_bytes(headers)) == row["before_declaration_headers_sha256"],
            "singleton continuation declaration headers differ: " + module)
    result = data
    normalized_headers = list(headers)
    for edit in edits:
        before, after = edit["before"], edit["after"]
        require(result.count(before.encode()) == edit["count"],
                "unexpected singleton continuation application count: " + module)
        result = result.replace(before.encode(), after.encode())
        # Normalize only the exact manifest-listed syntax, never arbitrary
        # header text or every occurrence of braces in a declaration.
        normalized_headers = [header.replace(before, after) for header in normalized_headers]
    after_headers = declaration_headers(result)
    require(after_headers == normalized_headers
            and digest(record_bytes(after_headers)) == row["after_declaration_headers_sha256"],
            "singleton continuation declaration headers changed: " + module)
    refinements = []
    for before, after in zip(headers, after_headers, strict=True):
        if before != after:
            name = re.search(r"\b(?:def|lemma|theorem|abbrev|instance|structure|class)\s+(\S+)", before).group(1)
            refinements.append({"declaration": name, "before_header": before, "after_header": after,
                                "before_sha256": digest(before.encode()), "after_sha256": digest(after.encode())})
    require([item["declaration"] for item in refinements] == row["notation_only_header_changes"]
            == list(SINGLETON_HEADER_REFINEMENTS.get(module, ()))
            and refinements == row["header_refinements"]
            and len(headers) - len(refinements) == row["declaration_headers_literal_unchanged"],
            "unregistered singleton declaration-header refinement: " + module)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong singleton continuation source postimage: " + module)
    return result


def quasi_transform(data, row):
    module = row["module"]
    require(module in QUASI_EDITS, "unreviewed quasi-measure-preserving module")
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong quasi-measure-preserving source preimage: " + module)
    require(row["replacements"] == [{"before": before, "after": after, "count": count}
                                    for before, after, count in QUASI_EDITS[module]],
            "quasi-measure-preserving edit scope differs: " + module)
    headers = declaration_headers(data)
    require(len(headers) == row["declaration_headers_unchanged"]
            and digest(record_bytes(headers)) == row["declaration_headers_sha256"],
            "quasi-measure-preserving declaration headers differ: " + module)
    result = data
    for edit in row["replacements"]:
        before, after = edit["before"].encode(), edit["after"].encode()
        require(result.count(before) == edit["count"],
                "unexpected quasi-measure-preserving application count: " + module)
        result = result.replace(before, after)
    require(declaration_headers(result) == headers,
            "quasi-measure-preserving declaration headers changed: " + module)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong quasi-measure-preserving source postimage: " + module)
    return result


def coordinate_family_transform(data, row):
    module = row["module"]
    require(module in COORDINATE_EDITS, "unreviewed Family003 coordinate module")
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong coordinate source preimage: " + module)
    require(row["replacements"] == [{"before": before, "after": after, "count": 1}
                                    for before, after in COORDINATE_EDITS[module]],
            "coordinate edit scope differs: " + module)
    headers = declaration_headers(data)
    require(len(headers) == row["declaration_headers_unchanged"]
            and digest(record_bytes(headers)) == row["declaration_headers_sha256"],
            "coordinate declaration headers differ: " + module)
    result = data
    for edit in row["replacements"]:
        before, after = edit["before"].encode(), edit["after"].encode()
        require(result.count(before) == 1, "unexpected coordinate application count: " + module)
        result = result.replace(before, after)
    require(declaration_headers(result) == headers, "coordinate declaration headers changed: " + module)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong coordinate source postimage: " + module)
    return result


def singleton_transform(data, row, element):
    # Lean's singleton syntax expands to this same application. Avoid the
    # competing set-builder parse without changing the element or the proof.
    module = row["module"]
    require(blob(data) == row["before_git_blob"] and digest(data) == row["before_sha256"],
            "wrong source preimage: " + module)
    singleton = element.encode()
    before = b"Ideal.span {" + singleton + b"}"
    after = b"Ideal.span (Singleton.singleton (" + singleton + b") : Set O)"
    require(data.count(before) == 1, "singleton count differs: " + module)
    result = data.replace(before, after)
    require(blob(result) == row["after_git_blob"] and digest(result) == row["after_sha256"],
            "wrong source postimage: " + module)
    return result


def record_bytes(record):
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def external_receipt_v9(record, source_identity):
    """Reconstruct the unchanged historical ten-module V9 source receipt."""
    row = frequency_manifest()
    require(digest(record_bytes(record)) == row["original_upstream_receipt_sha256"]
            and record["revision"] == row["original_revision"] and record["tree"] == row["original_tree"]
            and record["lakefile_sha256"] == row["original_config_sha256"]
            and record["source_modules"] == sorted(record["source_sha256"])
            and record["source_count"] == len(record["source_modules"]) == 2943
            and record["source_counts_by_library"] == {"OAI": 2924, "PrimeNumberTheoremAnd": 4, "RellichKondrachov": 15},
            "Family003 upstream inventory differs from reviewed release")
    _, value = manifest()
    sources = effective_inventory(record, value)
    require(sources[FREQUENCY] == row["before_sha256"], "FrequencyBlocks source differs")
    sources[FREQUENCY] = row["after_sha256"]
    global_encoding = global_encoding_manifest()
    require(digest(record_bytes(sources)) == row["effective_inventory_sha256"]
            == global_encoding["parent_effective_inventory_sha256"]
            and record["revision"] == global_encoding["original_revision"]
            and record["tree"] == global_encoding["original_tree"],
            "Family003 parent effective inventory differs")
    require(sources[GLOBAL_ENCODING] == global_encoding["before_sha256"], "GlobalEncoding source differs")
    sources[GLOBAL_ENCODING] = global_encoding["after_sha256"]
    caps = row_caps_manifest()
    require(digest(record_bytes(sources)) == global_encoding["effective_inventory_sha256"]
            == caps["parent_effective_inventory_sha256"] and record["revision"] == caps["original_revision"]
            and record["tree"] == caps["original_tree"], "RowCaps parent inventory differs")
    require(sources[ROW_CAPS] == caps["before_sha256"], "RowCaps source differs")
    sources[ROW_CAPS] = caps["after_sha256"]
    require(digest(record_bytes(sources)) == caps["effective_inventory_sha256"],
            "Family003 RowCaps inventory differs")
    smooth = smooth_tests_manifest()
    require(digest(record_bytes(sources)) == smooth["parent_effective_inventory_sha256"]
            and record["revision"] == smooth["original_revision"]
            and record["tree"] == smooth["original_tree"], "SmoothTests parent inventory differs")
    require(sources[SMOOTH_TESTS] == smooth["before_sha256"], "SmoothTests source differs")
    sources[SMOOTH_TESTS] = smooth["after_sha256"]
    require(digest(record_bytes(sources)) == smooth["effective_inventory_sha256"],
            "Family003 SmoothTests inventory differs")
    cusp = cusp_height_manifest()
    require(digest(record_bytes(sources)) == cusp["parent_effective_inventory_sha256"]
            and record["revision"] == cusp["original_revision"]
            and record["tree"] == cusp["original_tree"], "CuspHeight parent inventory differs")
    require(sources[CUSP_HEIGHT] == cusp["before_sha256"], "CuspHeight source differs")
    sources[CUSP_HEIGHT] = cusp["after_sha256"]
    require(digest(record_bytes(sources)) == cusp["effective_inventory_sha256"],
            "Family003 CuspHeight inventory differs")
    energy = compact_energy_manifest()
    require(digest(record_bytes(sources)) == energy["parent_effective_inventory_sha256"]
            and record["revision"] == energy["original_revision"]
            and record["tree"] == energy["original_tree"], "CompactEnergyFamilies parent inventory differs")
    require(sources[COMPACT_ENERGY] == energy["before_sha256"], "CompactEnergyFamilies source differs")
    sources[COMPACT_ENERGY] = energy["after_sha256"]
    require(digest(record_bytes(sources)) == energy["effective_inventory_sha256"],
            "Family003 effective inventory differs")
    # Both remaining coordinate modules are one V9 transition from the same
    # authenticated V8 inventory. No intermediate receipt implies acceptance.
    parent_inventory = digest(record_bytes(sources))
    coordinates = (seed_height_manifest(), conjugate_cusp_manifest())
    for coordinate in coordinates:
        module = coordinate["module"]
        require(parent_inventory == coordinate["parent_effective_inventory_sha256"]
                and record["revision"] == coordinate["original_revision"]
                and record["tree"] == coordinate["original_tree"],
                "Family003 coordinate parent inventory differs: " + module)
        require(sources[module] == coordinate["before_sha256"], "coordinate source differs: " + module)
        sources[module] = coordinate["after_sha256"]
    require(all(digest(record_bytes(sources)) == coordinate["effective_inventory_sha256"]
                for coordinate in coordinates), "Family003 coordinate effective inventory differs")
    return {**source_identity, "schema": "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9",
            "status": "APPLIED_SOURCE_ONLY", "manifest_sha256": MANIFEST_SHA256,
            "frequency_manifest_sha256": FREQUENCY_SHA256, "global_encoding_manifest_sha256": GLOBAL_ENCODING_SHA256,
            "row_caps_manifest_sha256": ROW_CAPS_SHA256,
            "smooth_tests_manifest_sha256": SMOOTH_TESTS_SHA256,
            "cusp_height_manifest_sha256": CUSP_HEIGHT_SHA256,
            "compact_energy_manifest_sha256": COMPACT_ENERGY_SHA256,
            "seed_height_manifest_sha256": SEED_HEIGHT_SHA256,
            "conjugate_cusp_manifest_sha256": CONJUGATE_CUSP_SHA256,
            "parent_effective_source_schema": "STEP4_FAMILY003_EFFECTIVE_SOURCE_V8",
            "parent_effective_inventory_sha256": parent_inventory,
            "oai_revision": row["original_revision"],
            "original_upstream_receipt_sha256": row["original_upstream_receipt_sha256"],
            "original_config_sha256": row["original_config_sha256"],
            "effective_config_sha256": row["effective_config_sha256"],
            "original_revision": REVISION, "original_patched_tree": BEFORE_TREE, "effective_tree": AFTER_TREE,
            "effective_source_sha256": sources, "source_change_count": 10, "restrict_only_tree": RESTRICT_TREE,
            "proof_acceptance": False, "canonical_admission": False}


def external_receipt(record, source_identity):
    """Authenticate the entire V9 parent before applying the exact V10 delta."""
    parent = external_receipt_v9(record, source_identity)
    sources = copy.deepcopy(parent["effective_source_sha256"])
    parent_inventory = digest(record_bytes(sources))
    kubota, consumers = kubota_character_manifest(), quasi_consumers_manifest()
    singletons = singleton_continuation_manifest()
    for value in (kubota, consumers, singletons):
        require(parent["schema"] == value["parent_effective_source_schema"]
                == "STEP4_FAMILY003_EFFECTIVE_SOURCE_V9"
                and parent_inventory == value["parent_effective_inventory_sha256"] == V9_INVENTORY_SHA256
                and record["revision"] == value["original_revision"]
                and record["tree"] == value["original_tree"],
                "Family003 V10 parent inventory differs")
    for row in (kubota, *consumers["rows"], *singletons["rows"]):
        module = row["module"]
        require(sources[module] == row["before_sha256"], "Family003 V10 source differs: " + module)
        sources[module] = row["after_sha256"]
    require(digest(record_bytes(sources)) == kubota["effective_inventory_sha256"]
            == consumers["effective_inventory_sha256"] == singletons["effective_inventory_sha256"],
            "Family003 V10 effective inventory differs")
    return {**parent, "schema": "STEP4_FAMILY003_EFFECTIVE_SOURCE_V10",
            "kubota_character_manifest_sha256": KUBOTA_CHARACTER_SHA256,
            "quasi_consumers_manifest_sha256": QUASI_CONSUMERS_SHA256,
            "singleton_continuation_manifest_sha256": SINGLETON_CONTINUATION_SHA256,
            "parent_effective_source_schema": parent["schema"],
            "parent_effective_source_receipt_sha256": digest(record_bytes(parent)),
            "parent_effective_inventory_sha256": parent_inventory,
            "effective_source_sha256": sources, "source_change_count": 31}


def external_configuration(config, stage, effective, row):
    require(digest(config.read_bytes()) == row["original_config_sha256"], "wrong original Family003 Lake config")
    text = effective_configuration(config, stage, effective)
    old = b'srcDir = ".family003/upstream/lean"'
    require(text.count(old) == 1, "original OAI Lake mapping missing or repeated")
    result = text.replace(old, f'srcDir = "{OAI_STAGE}"'.encode())
    require(digest(result) == row["effective_config_sha256"], "wrong effective Family003 Lake config")
    return result


def stage_oai(root, destination, record, overlays):
    # The complete upstream record is checked before any module becomes a
    # path. Copy only source files from its import closure, never cached objects.
    destination.mkdir()
    for module, expected in record["source_sha256"].items():
        if not module.startswith("OAI."):
            continue
        relative = Path(*module.split(".")).with_suffix(".lean")
        source = root / relative
        data = source.read_bytes()
        require(source.resolve() == source and digest(data) == expected, "original OAI source changed: " + module)
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if module in overlays:
            row, element = overlays[module]
            if module == CUSP_HEIGHT:
                data = cusp_height_transform(data, row)
            elif module == COMPACT_ENERGY:
                data = compact_energy_transform(data, row)
            elif module in COORDINATE_EDITS:
                data = coordinate_family_transform(data, row)
            elif module in QUASI_EDITS:
                data = quasi_transform(data, row)
            elif module in SINGLETON_CONTINUATION_EDITS:
                data = singleton_continuation_transform(data, row)
            else:
                data = coordinate_transform(data, row) if module == ROW_CAPS else singleton_transform(data, row, element)
        target.write_bytes(data)


def verify_oai(root, sources):
    expected = {Path(*m.split(".")).with_suffix(".lean"): sha for m, sha in sources.items() if m.startswith("OAI.")}
    require(root.is_dir() and not root.is_symlink(), "invalid OAI source directory")
    found = {}
    for path in root.rglob("*"):
        require(not path.is_symlink(), "symlink in OAI overlay")
        if not path.is_dir():
            relative = path.relative_to(root)
            require(path.is_file() and relative in expected, "unexpected OAI overlay file")
            found[relative] = digest(path.read_bytes())
    require(found == expected, "effective OAI sources changed")


def preflight_order(libraries, record):
    """Derive edited-leaf postorder from the complete authenticated import graph."""
    from qualify_family003 import PROOF_MODULE, module_path
    targets = {FREQUENCY, GLOBAL_ENCODING, ROW_CAPS, SMOOTH_TESTS, CUSP_HEIGHT,
               COMPACT_ENERGY, SEED_HEIGHT, CONJUGATE_CUSP, *QUASI_EDITS, *SINGLETON_CONTINUATION_EDITS}
    seen, active, ordered = set(), set(), []

    def visit(module):
        require(module not in active, "cycle in Family003 preflight import graph")
        if module in seen:
            return
        require(module in record["source_sha256"], "unregistered Family003 preflight module")
        active.add(module)
        data = module_path(libraries, module).read_bytes()
        require(digest(data) == record["source_sha256"][module], "Family003 preflight source changed")
        for imports in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", data.decode(), re.M):
            for dependency in imports.partition("--")[0].split():
                if dependency.split(".", 1)[0] in libraries:
                    visit(dependency)
        active.remove(module)
        seen.add(module)
        if module in targets:
            ordered.append(module)

    visit(PROOF_MODULE)
    require(seen == set(record["source_sha256"]) and set(ordered) == targets,
            "incomplete Family003 preflight import graph")
    return [(re.sub(r"(?<!^)(?=[A-Z])", "-", module.rsplit(".", 1)[1]).lower(), module) for module in ordered]


def prepare(stage, out, config, libraries, record, source_identity):
    data, value = manifest()
    relative = (HERE / "rellich-manifest.json").relative_to(REPO).as_posix()
    require(git(REPO, "show", "HEAD:" + relative) == data, "Rellich manifest not sealed")
    root = libraries["RellichKondrachov"]
    original(root, value)
    frequency = frequency_manifest()
    global_encoding = global_encoding_manifest()
    for name in (FREQUENCY_MANIFEST, GLOBAL_ENCODING_MANIFEST, ROW_CAPS_MANIFEST,
                 SMOOTH_TESTS_MANIFEST, CUSP_HEIGHT_MANIFEST, COMPACT_ENERGY_MANIFEST,
                 SEED_HEIGHT_MANIFEST, CONJUGATE_CUSP_MANIFEST, KUBOTA_CHARACTER_MANIFEST,
                 QUASI_CONSUMERS_MANIFEST, SINGLETON_CONTINUATION_MANIFEST):
        require(git(REPO, "show", "HEAD:" + (HERE / name).relative_to(REPO).as_posix()) ==
                (HERE / name).read_bytes(), "OAI compatibility manifest not sealed: " + name)
    result = external_receipt(record, source_identity)
    effective = stage / ".family003/rellich-lean435"
    new_config = stage / "family003-integration.toml"
    receipt = out / "external-compatibility.json"
    require(not effective.exists() and not new_config.exists() and not receipt.exists(), "external overlay already exists")
    effective.mkdir()
    # Archive the exact authenticated index tree, excluding all untracked files,
    # cached objects and the original .git directory.
    archive = git(root, "archive", BEFORE_TREE)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for member in tar:
            path = PurePosixPath(member.name)
            require(not path.is_absolute() and ".." not in path.parts, "invalid upstream archive path")
            if member.isdir():
                continue
            require(member.isfile(), "non-regular upstream archive entry")
            destination = effective / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(tar.extractfile(member).read())
            destination.chmod(member.mode)
    subprocess.run(["git", "init", "-q", str(effective)], check=True)
    subprocess.run(["git", "-C", str(effective), "add", "."], check=True)
    require(git(effective, "write-tree").decode().strip() == BEFORE_TREE, "external preimage tree mismatch")
    for index, (row, tree) in enumerate(zip(value["rows"], (RESTRICT_TREE, AFTER_TREE), strict=True)):
        source = effective / row["path"]
        source.write_bytes(transform(source.read_bytes(), value, index))
        subprocess.run(["git", "-C", str(effective), "add", "--", row["path"]], check=True)
        require(git(effective, "write-tree").decode().strip() == tree, "external postimage tree mismatch")
    stage_oai(libraries["OAI"], stage / OAI_STAGE, record, {
        FREQUENCY: (frequency, frequency["product"]),
        GLOBAL_ENCODING: (global_encoding, global_encoding["element"]),
        ROW_CAPS: (row_caps_manifest(), None),
        SMOOTH_TESTS: (smooth_tests_manifest(), smooth_tests_manifest()["element"]),
        CUSP_HEIGHT: (cusp_height_manifest(), None),
        COMPACT_ENERGY: (compact_energy_manifest(), None),
        SEED_HEIGHT: (seed_height_manifest(), None),
        CONJUGATE_CUSP: (conjugate_cusp_manifest(), None),
        KUBOTA_CHARACTER: (kubota_character_manifest(), None),
        **{row["module"]: (row, None) for row in quasi_consumers_manifest()["rows"]},
        **{row["module"]: (row, None) for row in singleton_continuation_manifest()["rows"]},
    })
    new_config.write_bytes(external_configuration(config, stage, effective, frequency))
    with (out / "family003-original.toml").open("xb") as stream:
        stream.write(config.read_bytes())
    with (out / "family003-effective.toml").open("xb") as stream:
        stream.write(new_config.read_bytes())
    receipt.write_bytes(record_bytes(result))
    verify(stage, out, config, libraries, record, source_identity)
    # Both the paper job and the independent analytic driver use this stage.
    # Check every transported OAI leaf first, with precisely the final config.
    from s3_execution import run
    for name, module in preflight_order(libraries, record):
        run(stage, out, "openai-" + name, ["lake", "--file", new_config.name, "--fail-fast",
                                          "build", "+" + module + ":olean"])
    return new_config


def verify(stage, out, config, libraries, record, source_identity):
    _, value = manifest()
    original(libraries["RellichKondrachov"], value)
    effective = stage / ".family003/rellich-lean435"
    new_config = stage / "family003-integration.toml"
    receipt = external_receipt(record, source_identity)
    require((out / "upstream.json").read_bytes() == record_bytes(record)
            and (out / "external-compatibility.json").read_bytes() == record_bytes(receipt),
            "external effective-source receipt mismatch")
    expected_sources = receipt["effective_source_sha256"]
    verify_oai(stage / OAI_STAGE, expected_sources)
    require((out / "family003-original.toml").read_bytes() == config.read_bytes()
            and (out / "family003-effective.toml").read_bytes() == new_config.read_bytes()
            == external_configuration(config, stage, effective, frequency_manifest()),
            "unreviewed external Lake changes")
    require(git(effective, "write-tree").decode().strip() == AFTER_TREE, "external effective tree changed")
    subprocess.run(["git", "-C", str(effective), "diff-files", "--quiet"], check=True)
    require(not git(effective, "ls-files", "--others", "--exclude-standard"), "untracked external source appeared")
    # Check all imported Rellich files against the effective source inventory.
    for module, expected_hash in expected_sources.items():
        if module.startswith("RellichKondrachov."):
            path = effective / Path(*module.split(".")).with_suffix(".lean")
            require(digest(path.read_bytes()) == expected_hash, "effective Rellich source changed")
    return receipt
