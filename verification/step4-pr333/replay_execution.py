"""Replay the preserved Step 4 scopes at one successor head, provisionally."""

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess

from intake_gate import OLD_ATTR as M22_ATTRIBUTED_SOURCE, permitted as intake_permitted
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from m37_policy import check_lexical
from replay_intake_transition import SOURCES as REPAIRED_INTAKE_SOURCES, authenticate as authenticate_repaired_intake


HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent.parent
PREFIX = "verification/step4-pr333/"
M37_HEAD = "bc8d5226f006d2db2c2e05a22e48249dd59b2ba4"
M39_HEAD = "c96129d922b43a20e2a7bc4d795bb03dc84347e3"
EXPECTED_FREEZE_ENV = "STEP4_SUCCESSOR_EXPECTED_FREEZE"
SLOW_ORDER_EXPECTED = "SlowOrderExpected"
SLOW_ORDER_FREEZE = "ac1f14e833d7067f0b1ebb78a238163023cd94d4"
SLOW_ORDER_BLOB = "3a634d52b8d365db7c8c015c9e369da9e0fa2f18"
SAMPLING_EXPECTED_PARENT = "816f31d0facd7bc329940789d4ef43488beaaf3b"
SAMPLING_EXPECTED_FREEZE = "07cc58257f74e0f20003d0e896f6b65a4823f500"
SAMPLING_EXPECTED_REPAIRS = {
    "SamplingJetExpected": (
        "55f78f8b5885f95bd05d0f8a00fa2fb2f3b7f7bd", "7c5f990ee68987a788b8266213d4314cd01de9af",
    ),
    "SamplingTailExpected": (
        "fb1e0fd83c39270a914d8430dc303a3e947df414", "cb160a7af1e716d3c8db1fd09c3813d66746ee86",
    ),
}
WEIGHTED_EXPECTED = "WeightedExpected"
WEIGHTED_EXPECTED_PARENT = "748bccd98c44d38f6afa3c22d978c975e46348c0"
WEIGHTED_EXPECTED_FREEZE = "46e3063f8931354e04540e227074ed683371cc70"
WEIGHTED_EXPECTED_OLD_BLOB = "7bf40584cd4db67853a922b79cac23ab2a1a1e5e"
WEIGHTED_EXPECTED_BLOB = "e734402c1d91a78a59154b7e8b0c5ef22ad2b414"
REBASE_EXPECTED = "RebaseExpected"
REBASE_EXPECTED_PARENT = "44c46750b966b45f00895cab61e7c2067bea3ea6"
REBASE_EXPECTED_FREEZE = "ad5f5905baec10993596b390f4c39ce026fbd488"
REBASE_EXPECTED_OLD_BLOB = "d9bc40a769ca1585dee70c76db52e2efa3f4f3a5"
REBASE_EXPECTED_BLOB = "b0fb0603c4dbc803f74b70a0e0f0a3ee349935b8"
M15_COVERAGE_EXPECTED = "ContinuationCoverageExpected"
M15_COVERAGE_EXPECTED_HISTORICAL = "b28fc826af9061360ac935b696128871b59fb9a8"
M15_COVERAGE_EXPECTED_PARENT = "a10824fcc869687a78470aaa0ce857a64f3dbd18"
M15_COVERAGE_EXPECTED_FREEZE = "16b71e03c13ac2c5f291295cdc909c8cad576eb3"
M15_COVERAGE_EXPECTED_OLD_BLOB = "5058d2fed484ae9ef32c3b187e9f19e1f85fd1ef"
M15_COVERAGE_EXPECTED_BLOB = "9c0b4bcea422cc71638c4a4cfd77f0f3714b9b01"
M15_COVERAGE_SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M15SourceJoinCandidate.lean"
M15_COVERAGE_SOURCE_OLD_BLOB = "a330f2fcec0506479b9b367bcf05f6fd6ea53812"
M15_COVERAGE_SOURCE_BLOB = "05403b94006d7f3fb7072eec86e488abfa6bfcc7"
M21_PRESPREAD_EXPECTED = "ContinuationPreSpreadExpected"
M21_PRESPREAD_EXPECTED_HISTORICAL = "3ac3f6fa4284ded0726fe8712907e7561c2e2ded"
M21_PRESPREAD_EXPECTED_PARENT = "5a2155aae6aefda684b6e183fc149a2332012cd5"
M21_PRESPREAD_EXPECTED_FREEZE = "0f6a35830da2936bba45ea55bcd28d10caa9d587"
M21_PRESPREAD_EXPECTED_OLD_BLOB = "aa73590d6ee3e0eca7fc93f3d19dd5add8063799"
M21_PRESPREAD_EXPECTED_BLOB = "2d842fe3a7d81e5ff0eeec0a71d0f0d1a47f7c35"
M24_M25_EXPECTED_HISTORICAL = "07a44e20b5acfc817c2a7f6341105999fb6aee15"
M24_M25_EXPECTED_PARENT = "9bbf52776e75a0f3239545ddf5accd51450b90e4"
M24_M25_EXPECTED_FREEZE = "3042d0e1dfd0efeed829fcd95664b7598d24bdc2"
M24_M25_EXPECTED_REPAIRS = {
    "ContinuationM24FillingExpected": (
        "8a1166c653e5ecec3965712c065437cd76a71d1e", "091a905449536e4f42d6eb860e5b01884ba59dd1",
    ),
    "ContinuationM25Expected": (
        "61056cd2122df7068a1ed50820fc4bb014dca6be", "9da1448895d9089cb6deee9f24c4a415fa0950ec",
    ),
}
M26_EXPECTED = "ContinuationM26Expected"
M26_EXPECTED_PARENT = "3042d0e1dfd0efeed829fcd95664b7598d24bdc2"
M26_EXPECTED_FREEZE = "933ec0377ee060fe211c0df9cdb34bd37fefdbc7"
M26_EXPECTED_OLD_BLOB = "07b8c1ce9d11d609257afbdd35854d03ed720147"
M26_EXPECTED_BLOB = "80b6a93c9ddf34052cf829f65ed713690bafab26"
GWIN02_SCOPE = "gwin02-root-qualification"
GWIN02_ROOT = "Zeta23.Step4Compression.Analytic.GWIN.gamma_weight_normalization"
GWIN02_SOURCE = "Zeta23/Step4Compression/Analytic/GWIN/GammaMoments.lean"
GWIN02_SOURCE_BLOB = "79d76af3b79aae4f65046b4aa0c4af99aac76265"
GWIN02_EXPECTED = "Step4PR333Expected.AdditionalWeighted.GWIN02"
GWIN02_EXPECTED_ORIGIN = "3a868b8e27a159247391a1b691eb5886a42310fa"
GWIN02_EXPECTED_BLOB = "8f975804b0d865efaa3098cc6db5d9ed3e7538b6"
SLACK_SCOPE = "s34slack-root-qualification"
SLACK_ROOT = "Zeta23Arithmetic.Research.Step4Compression.S34Slack.remainder_bound_of_power_slack_budget"
SLACK_SOURCE = "Zeta23Arithmetic/Research/Step4Compression/S34Slack/RelaxedScaleBalance.lean"
SLACK_SOURCE_BLOB = "aefb82ae18d5029a88c520a98fe2c89100c63d53"
SLACK_EXPECTED = "Step4PR333Expected.Generic.S34S01"
SLACK_EXPECTED_ORIGIN = "119d2c12183e7950321e66ae37509a5cae0fa236"
SLACK_EXPECTED_BLOB = "d63725a1a10837e135730afea8114617d4bb8767"
M50_POPULATION_SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"
M50_POPULATION_R19_BLOB = "739da316cfad247c785018c9bb8e16fac9daf2f2"
M50_POPULATION_R3_BLOB = "c548f4db290421831295bc14b7b32828a45192b5"
M50_POPULATION_R3_REPAIR = "092375a6c10a3b65375bf109c62b4daa282418ff"
CONTINUATION = "Zeta23Arithmetic/Research/Step4Compression/Continuation/"
M35_RECEIVER = CONTINUATION + "M35IsotypicReceiver.lean"
M35_RECEIVER_ORIGINAL = "1543892fce242578f2d010c118678ba981c52baa"
M35_RECEIVER_R3 = "e23fc4e6908fb880172ae89679060c1645908721"
M35_RECEIVER_CAST = "b5333b788fee7e4d6a39840da844dd1f23261dad"
M35_CAST_PARENT = "99868b101f229caae4bf362667a40818163ebdc4"
M35_CAST_REPAIR = "fb063317f24ed9e21a477970c681210d6463cc63"
M55_FULL_SCOPE = "continuation-m55-full-actual-attributed"
M55_INVARIANTS = CONTINUATION + "M55ActualInvariants.lean"
M55_INVARIANTS_ORIGINAL = "c91ec5c8bcbe38f254370fb0c3cc6edb953a7d20"
M55_INVARIANTS_EXPLICIT = "b7a4027e04f6371dcfbd36799e4e96f1b45273ec"
M55_INTEGRATION = "b21b8cde412e787c92906a5da743b1ebe46bbad8"
M55_DONOR = "76711b31b39578219718234b49ad35cf1a6fdf35"
M55_CLEARING = {
    CONTINUATION + "M55ClearingArithmetic.lean": "249e93938c9c04c7777fad23e0958d32100beb77",
    CONTINUATION + "M55ExplicitClearing.lean": "c25d1b17544a9de6de117145eb999ba6a8521c18",
}
CALIBRATION_FILE = "Zeta23/Step4Compression/Weighted/S2/Calibration.lean"
COMPACT_EPOCHS = {"compact", "calibration"}
REPLAY_LAKEFILE_SHA256 = {
    "host": "d25733c0d58c0bf748e4205e1f1353ac690d6d85cecac434d0da4af76f91a001",
    "compact": "8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272",
}
RESEARCH_INTAKES = {
    'continuation-m51-m50-handoff-attributed': {'owner': 'M51-M50-HANDOFF',
     'attributed': True,
     'expected_file': 'M51M50HandoffExpected',
     'expected_freeze': 'efd38959286d49533323f22d74f082572ef5f2a5',
     'expected_parent': '49a51d5dcc211033c7651051c66dd1f4e116ef89',
     'expected_blob': '04a70e0e33165e44b91cc54972f3bc3d1c81700c',
     'expected_provenance': 'M51_SECTION_5_RETAINED_ARITHMETIC_M50_INTERFACE_CONSUMERS',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean': 'f076ce61e19f8442c77a36081e8b87ffa9e2c1f1'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_signed_selector_candidate': ('Step4PR333Expected.M51M50Handoff.Signed',
                                                                                                         'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_restricted_selector_candidate': ('Step4PR333Expected.M51M50Handoff.Restricted',
                                                                                                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_schedule_candidate': ('Step4PR333Expected.M51M50Handoff.Schedule',
                                                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean')},
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean': 'de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean': '45f3e4d58249897874cc4c373b4dee928d8efac6'}},
    "continuation-m43-actual-isotypic-attributed": {
        "owner": "M43-ACTUAL-ISOTYPIC",
        "attributed": True,
        "expected_file": "M43ActualIsotypicExpected",
        "expected_parent": "fbc8ce2e140788c0477af46b20152bc243a61b3a",
        "expected_freeze": "d79fa2d065050150ed7cbf7d36f19fa91128df58",
        "expected_blob": "5745aab12cca9ffc5ee4ff82127bc8f32b091590",
        "expected_provenance": "M43_ACTUAL_EIGENCOPY_BLOCKS_AND_LITERAL_S3_TARGET",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43ActualBlocks.lean": "b82b07aabe3967c9cb45dd84cb27614fe4e363ca",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43IsotypicJoin.lean": "5006b73ed5dddc68d6ea4fba732140871e35d2a2",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean": "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean": "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Data.m43_actual_blocks_candidate": ("Step4PR333Expected.M43ActualIsotypic.PhysicalBlocks",
                "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43ActualBlocks.lean"),
            "Data.m43_isotypic_of_lifted_energy": ("Step4PR333Expected.M43ActualIsotypic.LiftedEnergyReceiver",
                "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43IsotypicJoin.lean"),
            "Data.m43_actual_isotypic_candidate": ("Step4PR333Expected.M43ActualIsotypic.ActualCertificate",
                "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43IsotypicJoin.lean"),
            "Data.m43_isotypic_supplier_candidate": ("Step4PR333Expected.M43ActualIsotypic.LiteralSupplier",
                "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43IsotypicJoin.lean"),
        },
    },
    'continuation-m35-actual-orbit-average-attributed': {'owner': 'M35-ACTUAL-ORBIT-AVERAGE',
         'attributed': True,
         'expected_file': 'M35ActualOrbitAverageExpected',
         'expected_parent': '141788d5297d2f97f3cab4337f4e1562db562e22',
         'expected_freeze': '9f490e77507fbb034f94055b313e7a2b24c867cb',
         'expected_blob': 'e441cd570e6df9ca19b5d2ba3c6484f194ab4ac1',
         'expected_notation_scope_repair': {'parent': '4dbfee90c4b34c4848b6fd29b3a03fa6249defa4',
                                            'freeze': '851b5212d74b156e23afd8d01f93bf17fd0fd316',
                                            'blob': '9fbd25822b9961f9912e3770e26418f18e926601'},
         'expected_provenance': 'M35_ACTUAL_ORBIT_AVERAGE_ARCHIVE_SEPARATELY_STATED',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualOrbitDefs.lean': '44c356c7622c1900fc5eca92800111191fc6b9f2',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualOrbit.lean': '3a0b5de5623356148d03a5c947eabb8f60bb470d',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean': '44ddc990479d9ea19c6a7f62f501814836e939ee'},
         'roots': {'Data.m35_physical_mean_commutes': ('Step4PR333Expected.M35ActualOrbitAverage.MeanCommutes',
                                                       'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean'),
                   'Data.m35_physical_mean_symmetric': ('Step4PR333Expected.M35ActualOrbitAverage.MeanSymmetric',
                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean'),
                   'Data.m35_physical_mean_energy': ('Step4PR333Expected.M35ActualOrbitAverage.LiteralMeanEnergy',
                                                     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean'),
                   'Data.m35_physical_eigenspace_split': ('Step4PR333Expected.M35ActualOrbitAverage.ActualEigenspaceSplits',
                                                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean')}},
    'continuation-m35-physical-blocks-receiver-attributed': {'owner': 'M35-PHYSICAL-BLOCKS-RECEIVER',
         'attributed': True,
         'expected_file': 'M35PhysicalBlocksReceiverExpected',
         'expected_parent': '224c99f3eb98105c760b9bc30e1cc565f0ca143e',
         'expected_freeze': 'dc9cd47bf33fa12c3d138bea2848e3ecd7073859',
         'expected_blob': 'b9e891073d2d1a633fea47f6beb715883674bf0c',
         'expected_provenance': 'M35_PHYSICAL_BLOCKS_RECEIVER_ARCHIVE_SEPARATELY_STATED',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalBlocks.lean': 'dc82d3c96b9fece0c46f76ab77e33d37ee59dad3',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiver.lean': '1543892fce242578f2d010c118678ba981c52baa'},
         'roots': {'Data.m35_isotypic_of_physical_blocks': ('Step4PR333Expected.M35PhysicalBlocksReceiver.ConditionalIsotypicCertificate',
                                                            'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiver.lean')}},
    "continuation-m43-orbit-matrix": {
        "owner": "M43-FINITE-ORBIT-MATRIX",
        "expected_file": "M43OrbitMatrixExpected",
        "expected_parent": "04d5f156dd2c42f85a0c65b23fd3a1bd24d2efb4",
        "expected_freeze": "3ce44f92a9726b2f898b0644a482a69fdfc8560b",
        "expected_blob": "d2958d609356e6f87beb7923ae8e77466e8ebf7b",
        "expected_provenance": "M43_ACTUAL_BLOCKS_GENERIC_ORBIT_TRANSPORT_STATEMENTS",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43OrbitMatrixCore.lean":
                "9ad6b61f3b70379be1c5d8090d70365f307511d9",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_mean":
                ("Step4PR333Expected.M43OrbitMatrix.AverageCoordinates",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43OrbitMatrixCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_covariance":
                ("Step4PR333Expected.M43OrbitMatrix.CovariantProjection",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43OrbitMatrixCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_invariant_copy_matrix":
                ("Step4PR333Expected.M43OrbitMatrix.FixedCopyProjection",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43OrbitMatrixCore.lean"),
        },
    },
    'continuation-m35-actual-physical-attributed': {'owner': 'M35-ACTUAL-PHYSICAL',
                                                 'attributed': True,
                                                 'expected_file': 'M35ActualPhysicalExpected',
                                                 'expected_parent': '845b397971960846cb2f570804e4f8d1d71896fd',
                                                 'expected_freeze': 'ecd8da6eae587fc2e131742095a9e27f3742efed',
                                                 'expected_blob': '0c2aa4456c5940b615c0ba6377fd189c751e4504',
                                                 'expected_provenance': 'M35_ARCHIVE_ACTUAL_THETA_METRIC_AND_PHYSICAL_ENERGY_SEPARATELY_STATED',
                                                 'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergyDefs.lean': '5e63d31c404f3e5ba45babd2ac788057c62020e3',
                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualMetric.lean': '71556c59aaacac12a97ab98faf34003b060c58ac',
                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean': 'a43d54aaf5e31c6ef8dd7cdcaf733560b492aaa5'},
                                                 'roots': {'Data.m35_theta_injective': ('M35ActualPhysicalExpected.ThetaInjective',
                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualMetric.lean'),
                                                           'Data.m35_actual_rows_metric_candidate': ('M35ActualPhysicalExpected.ActualRowsMetric',
                                                                                                     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualMetric.lean'),
                                                           'Data.m35_lift_map_injective': ('M35ActualPhysicalExpected.LiftMapInjective',
                                                                                           'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean'),
                                                           'Data.m35_lifted_dim': ('M35ActualPhysicalExpected.LiftedDimension',
                                                                                   'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean'),
                                                           'Data.m35_actual_lifted_energy': ('M35ActualPhysicalExpected.LiftedEnergy',
                                                                                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean')}},
    "continuation-m34-actual-archive-attributed": {
        "owner": 'M34-ACTUAL-ARCHIVE',
        "attributed": True,
        "expected_parent": '155b08038f7b2a7cec5678496891a9296379448c',
        "expected_freeze": '34e3bec8e9e62d13529c8498489563abf27a509e',
        "expected_file": 'M34ActualArchiveExpected',
        "expected_blob": 'b6dee9d1f4ba2746a6ae149711e3c12b36b3c666',
        "expected_notation_scope_repair": {
            "parent": "6de7459325c5e560f359bd05a43b04bada128be1",
            "freeze": "e5ec9792d6f21d469288b79cb61f73388d14f429",
            "blob": "02365cb40ff4c5ba8826d9589cc8bb004fcfb3d3",
        },
        "expected_namespace_repair": {
            "parent": "8494036ff009bddeada20ee92c90aee2a14c90cb",
            "freeze": "c2683b1023c99dd04cb69bb6816f6d2febed99b7",
            "blob": "c5c7f1e01d48f781c4b5e8443247eef155ad7c43",
        },
        "expected_provenance": 'M34_ARCHIVE_ACTUAL_LITERAL_WORD_AND_VACUUM_INDEPENDENT_STATEMENTS',
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWordDefs.lean": "550d899393c5406903e97235c14ce198455e3775",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationPrice.lean": "81170b5db7bfbba553d2cd5f8f8e60ee64ae7004",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean": "d003fee2541433be55eaf6391c9b7c97ffd93c51",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean": "4639b45d103edb7c95b33cccf536831e05a83132",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualChain.lean": "be9fbf13a9a4525903475b4b7b57a41956d123e7",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_sat_det":
                ("Step4PR333Expected.M34ActualArchive.LocalSaturation",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationPrice.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_actual_coset_word":
                ("Step4PR333Expected.M34ActualArchive.CosetWord",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_actual_word_injective":
                ("Step4PR333Expected.M34ActualArchive.WordInjective",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_actual_word_nonempty":
                ("Step4PR333Expected.M34ActualArchive.WordNonempty",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_vacuum_hasSum_of_letter_budget":
                ("Step4PR333Expected.M34ActualArchive.HasSumOfBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_letter_price":
                ("Step4PR333Expected.M34ActualArchive.LocalLetterPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_letter_budget":
                ("Step4PR333Expected.M34ActualArchive.LetterBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_vacuum_hasSum":
                ("Step4PR333Expected.M34ActualArchive.VacuumHasSum",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean"),
            "Data.m34_actual_arrow_tail":
                ("Step4PR333Expected.M34ActualArchive.ArrowTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean"),
            "Data.m34_actual_chain_factors":
                ("Step4PR333Expected.M34ActualArchive.ChainFactors",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualChain.lean"),
        },
    },
    'continuation-m49-attributed-handoff-source': {'owner': 'M49-ATTRIBUTED-PROVENANCE',
     'attributed': True,
     'expected_file': 'M49AttributedHandoffExpected',
     'expected_parent': '78a8fedd7f060f8cd86ffc468d48df7a6d5985cd',
     'expected_freeze': '4b2f4baf5f33f336bde331542dbf11ddfcb91a17',
     'expected_blob': 'e91aa37f945896587dbae4d3f0528e660b3f94b9',
     'expected_provenance': 'M49_ARCHIVED_ATTRIBUTED_RECONSTRUCTION_SEPARATELY_STATED',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean': '4164410da6e216e12e3c76cfed191913bf1a8845'},
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M22AttributedGeneratorRefactor.lean': '23a0faab97a6f94d0e035c9ebf4882e6b61c1eb9',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean': 'dca2d9e3bfb50b01266852e2562c8dfc00f9c47d',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean': 'd47d87c2fa9939da9add0058929d169e86240fa1',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean': '36fa26f6271aea064edee01e3794a302eea87137',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25AggregateComposition.lean': '6ce0bbe0591e195b73a9750201231e66035833ec',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CommonCompletion.lean': '3397a7912ff8aff8b9267defd2ed07c73bad3f04',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean': 'd6e05f828f656af0ea70252506d78ba7fd46695c',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean': '466114461408e166953083b13767ae9bef76114e',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean': '346e08780b5a7e386b53969be7ed290bc814fea4'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_tagged_candidate': ('Step4PR333Expected.M49AttributedHandoff.Tagged',
                                                                                                           'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_paid_candidate': ('Step4PR333Expected.M49AttributedHandoff.Paid',
                                                                                                         'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_selected_lower_candidate': ('Step4PR333Expected.M49AttributedHandoff.SelectedLower',
                                                                                                                   'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_aggregate_type_candidate': ('Step4PR333Expected.M49AttributedHandoff.AggregateType',
                                                                                                                   'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_remainder_candidate': ('Step4PR333Expected.M49AttributedHandoff.Remainder',
                                                                                                              'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_attributed_exact_long_type_candidate': ('Step4PR333Expected.M49AttributedHandoff.ExactLongType',
                                                                                                                    'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean')}},
    'continuation-m50-attributed-handoff-source': {'owner': 'M50-ATTRIBUTED-PROVENANCE',
     'attributed': True,
     'expected_file': 'M50AttributedHandoffExpected',
     'expected_parent': '8f38f4daae5c0ab47b85ff8df177e623d979de12',
     'expected_freeze': 'ba770edfdec2201169a9f3c6c9a6521df5c5f533',
     'expected_blob': 'e2c89b6750f738ed70270d068fab9398cdd91f99',
     'expected_provenance': 'M50_ARCHIVED_ATTRIBUTED_RECONSTRUCTION_SEPARATELY_STATED',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50AttributedHandoff.lean': '78d157ef509b9af42a63523c83f82f041939abb4'},
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M22AttributedGeneratorRefactor.lean': '23a0faab97a6f94d0e035c9ebf4882e6b61c1eb9',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean': 'dca2d9e3bfb50b01266852e2562c8dfc00f9c47d',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean': 'd47d87c2fa9939da9add0058929d169e86240fa1',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean': '36fa26f6271aea064edee01e3794a302eea87137',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25AggregateComposition.lean': '6ce0bbe0591e195b73a9750201231e66035833ec',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CommonCompletion.lean': '3397a7912ff8aff8b9267defd2ed07c73bad3f04',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean': 'd6e05f828f656af0ea70252506d78ba7fd46695c',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean': '466114461408e166953083b13767ae9bef76114e',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean': '346e08780b5a7e386b53969be7ed290bc814fea4',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Downstream.lean': '4a5bebeff81ae0843049dfce6aefce1f57b40d57',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Population.lean': 'a0d64f9b6dfb2726cace7a94660363ce6274d360',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean': 'de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean': '622cf4d75026d18241279e8eeee6946145d0c228',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean': '45f3e4d58249897874cc4c373b4dee928d8efac6'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_attributed_tagged_supply': ('Step4PR333Expected.M50AttributedHandoff.TaggedSupply',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50AttributedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_attributed_six_candidate': ('Step4PR333Expected.M50AttributedHandoff.SixWithSelector',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50AttributedHandoff.lean')}},
    'continuation-m47-physical-covariance-attributed': {'owner': 'M47-PHYSICAL-COVARIANCE',
         'attributed': True,
         'expected_file': 'M47PhysicalCovarianceExpected',
         'expected_parent': '3464efd469de1c660b174e3d65869c036ddafc2f',
         'expected_freeze': '5bbf8f678a8f56d103828c851a22e520966d0852',
         'expected_blob': '40d5deb2d6c44cc4ab119bb76c1bfa2453c4f114',
         'expected_provenance': 'M47_ARCHIVE_PHYSICAL_COVARIANCE_SEPARATELY_STATED',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean': '92835b9ea3032367c96a7678957a07aa099c7c84',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean': '34ffc85b029ac8fbab9825e72a30b496b6860eba',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47CovarianceReceipt.lean': 'e3d2cf1126daf74521338c67d5b4bd83ca6b0507'},
         'roots': {'Data.m47_theta_injective': ('Step4PR333Expected.M47PhysicalCovariance.ThetaInjective',
                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_lift_map_injective': ('Step4PR333Expected.M47PhysicalCovariance.LiftMapInjective',
                                                   'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_lifted_dim': ('Step4PR333Expected.M47PhysicalCovariance.LiftedDimension',
                                           'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_good_commute': ('Step4PR333Expected.M47PhysicalCovariance.GoodProjectorCommutes',
                                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_row_rep_coe': ('Step4PR333Expected.M47PhysicalCovariance.ActualRowAction',
                                            'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_actual_orbit_maps': ('Step4PR333Expected.M47PhysicalCovariance.ActualOrbitMaps',
                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_principal_metric_invariant': ('Step4PR333Expected.M47PhysicalCovariance.PrincipalMetricInvariant',
                                                           'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_row_metric_invariant': ('Step4PR333Expected.M47PhysicalCovariance.RowMetricInvariant',
                                                     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_physical_rep_apply': ('Step4PR333Expected.M47PhysicalCovariance.LiftIntertwines',
                                                   'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_physical_unitary': ('Step4PR333Expected.M47PhysicalCovariance.PhysicalUnitary',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_physical_range_covariance': ('Step4PR333Expected.M47PhysicalCovariance.PhysicalRangeCovariance',
                                                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean'),
                   'Data.m47_actual_covariance_candidate': ('Step4PR333Expected.M47PhysicalCovariance.ProposedCovarianceReceipt',
                                                            'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47CovarianceReceipt.lean')}},
    'continuation-m28-scalar': {'owner': 'M28-SCALAR',
     'expected_file': 'M28ScalarExpected',
     'expected_freeze': '1bad3e9c742763453923736639960ae9b6355b24',
     'expected_parent': '087629a6e864ba2cbc4e094ee2a41d905c6781a0',
     'expected_blob': '0921dc5b10c712c4968556039cfa0b927c2588ad',
     'expected_provenance': 'M28_ARCHIVED_SEPARATE_EXPECTED_STATEMENTS',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean': 'e46cd5f2c1e6c1fb75cc99ae25dbe3e761a4caba'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_column_charge': ('Step4PR333Expected.ContinuationM28.ColumnCharge',
                                                                                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_half_tail_scalar': ('Step4PR333Expected.ContinuationM28.HalfTail',
                                                                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_joint_tolerance_budget': ('Step4PR333Expected.ContinuationM28.JointTolerance',
                                                                                                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_same_family_limits': ('Step4PR333Expected.ContinuationM28.SameFamilyLimits',
                                                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean')}},
    'continuation-m28-paid-source-attributed': {'owner': 'M28-SOURCE',
     'expected_file': 'M28Expected',
     'expected_freeze': 'a001443ff0ef9b5d6dc95844b4027717a4aa7a18',
     'expected_parent': '1bad3e9c742763453923736639960ae9b6355b24',
     'expected_blob': 'c370e894939fa3266453573ca33f21b56c989346',
     'expected_notation_scope_repair': {'parent': 'a10824fcc869687a78470aaa0ce857a64f3dbd18',
                                        'freeze': '1ca670520c7782f6d76e8bf5401ede2d5b7f7283',
                                        'blob': 'ea1f8e34ac020b20249fb556cb937908f50977f5'},
     'expected_provenance': 'M28_ARCHIVED_SEPARATE_EXPECTED_STATEMENTS',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28CoverageDefinitions.lean': 'ec1cc7147dc0c3e84735f6b286077ea6ba1babb4',
                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralJoin.lean': '856903df3ca400386476b4e8359d5d5f4be957fb',
                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28JointCompletion.lean': '30658ed4381ba53438d152805b121a7c3fcd2f83'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_direct_of_half': ('Step4PR333Expected.ContinuationM28.DirectOfHalf',
                                                                                              'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralJoin.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_half_of_diagonal_trace': ('Step4PR333Expected.ContinuationM28.HalfOfDiagonalTrace',
                                                                                                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralJoin.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_joint_coverage_of_half': ('Step4PR333Expected.ContinuationM28.JointCoverageOfHalf',
                                                                                                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralJoin.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_joint_receipts_of_half_paid': ('Step4PR333Expected.ContinuationM28.JointReceipts',
                                                                                                           'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28JointCompletion.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m28_joint_suppliers_of_half_paid': ('Step4PR333Expected.ContinuationM28.JointSuppliers',
                                                                                                            'Zeta23Arithmetic/Research/Step4Compression/Continuation/M28JointCompletion.lean')},
     'attributed': True,
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25AggregateComposition.lean': '6ce0bbe0591e195b73a9750201231e66035833ec',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CommonCompletion.lean': '3397a7912ff8aff8b9267defd2ed07c73bad3f04',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean': 'd6e05f828f656af0ea70252506d78ba7fd46695c',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean': '466114461408e166953083b13767ae9bef76114e',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean': '346e08780b5a7e386b53969be7ed290bc814fea4'}},
    'continuation-m49-remaining-receivers-attributed': {'owner': 'M49-DIRECT-AND-SAME-RECEIPT',
     'attributed': True,
     'expected_file': 'M49RemainingReceiversExpected',
     'expected_parent': 'a54d7a332a635546f1c7dc3102cc031fc14ce5a3',
     'expected_freeze': 'adec6fc4cd3cf0dd81015c8966d876bc2ad943d5',
     'expected_blob': '2a5d54de98819c59ce24b27e7759a46f02e1cf66',
     'expected_provenance': 'M49_ARCHIVE_DIRECT_LONG_AND_SAME_RECEIPT_SEPARATELY_STATED',
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean': '286680c8b37d9eb60b24915e67272fdf13bfc61e',
                      'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean': '59d297d6310c99bc6851a1607091d0910f75c27f'},
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean': 'd6e05f828f656af0ea70252506d78ba7fd46695c',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean': '466114461408e166953083b13767ae9bef76114e',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean': '346e08780b5a7e386b53969be7ed290bc814fea4'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_long_five_halves': ('Step4PR333Expected.M49RemainingReceivers.LongFiveHalves',
                                                                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_exact_long_direct': ('Step4PR333Expected.M49RemainingReceivers.ExactLongDirect',
                                                                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_paid_of_tagged': ('Step4PR333Expected.M49RemainingReceivers.PaidOfTagged',
                                                                                              'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_selected_lower_of_tagged': ('Step4PR333Expected.M49RemainingReceivers.SelectedLowerOfTagged',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean')}},
    "continuation-m48-retained-short-attributed": {
        "owner": "M48-RETAINED-SHORT",
        "attributed": True,
        "expected_file": "M48AttributedShortExpected",
        "expected_parent": "108ca3cedc9847109240c505b56c92d4682542b7",
        "expected_freeze": "04f9eca8a1920b7844b56f6d355393e86b6c57c8",
        "expected_blob": "378b4725f9fb18f1b60a165aab389f6416b905f4",
        "expected_provenance": "M48_ARCHIVED_ATTRIBUTED_SOURCE_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48RetainedShort.lean": "3bbaed3693219daf33e6db17b3844a4ae5632894",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean": "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean": "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_retained_normalization_candidate":
                ("Step4PR333Expected.M48AttributedShort.Normalization",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48RetainedShort.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_retained_exact_short_from_m47_candidate":
                ("Step4PR333Expected.M48AttributedShort.ExactShortOfRetainedSource",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48RetainedShort.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_retained_strong_prefix_candidate":
                ("Step4PR333Expected.M48AttributedShort.StrongPrefix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48RetainedShort.lean"),
        },
    },
    "continuation-m48-attributed-short-source": {
        "owner": "M48-ATTRIBUTED-SHORT",
        "attributed": True,
        "expected_file": "M48AttributedShortExpected",
        "expected_parent": "108ca3cedc9847109240c505b56c92d4682542b7",
        "expected_freeze": "04f9eca8a1920b7844b56f6d355393e86b6c57c8",
        "expected_blob": "378b4725f9fb18f1b60a165aab389f6416b905f4",
        "expected_provenance": "M48_ARCHIVED_ATTRIBUTED_SOURCE_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean": "6b83435f53302af499c4ea32de9848440f6f9dd2",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean": "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean": "36fa26f6271aea064edee01e3794a302eea87137",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean": "dca2d9e3bfb50b01266852e2562c8dfc00f9c47d",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_attributed_normalization_candidate":
                ("Step4PR333Expected.M48AttributedShort.Normalization",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_attributed_strong_prefix_candidate":
                ("Step4PR333Expected.M48AttributedShort.StrongPrefix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_attributed_short_type_candidate":
                ("Step4PR333Expected.M48AttributedShort.ExactShortOfAttributedSource",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean"),
        },
    },
    "continuation-m48-fixed-prefix-bridge": {
        "owner": "M48-FIXED-PREFIX-BRIDGE",
        "attributed": True,
        "expected_file": "M48FixedPrefixBridgeExpected",
        "expected_parent": "04f9eca8a1920b7844b56f6d355393e86b6c57c8",
        "expected_freeze": "fff1eee7db046bb932d3679e32c0c8b583a39f85",
        "expected_blob": "1eedc862d1d9bab1f2395964ddb6b69b791ea50b",
        "expected_provenance": "M48_ARCHIVED_ATTRIBUTED_SOURCE_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48M25BridgeDefs.lean": "5c16a9a6c5a0047ffc52f59b747737eff244cb50",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48M25Bridge.lean": "6fbf4aca7b9ae8718dd8d2e0925878738e28123d",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean": "d6e05f828f656af0ea70252506d78ba7fd46695c",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CommonCompletion.lean": "3397a7912ff8aff8b9267defd2ed07c73bad3f04",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean": "466114461408e166953083b13767ae9bef76114e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean": "346e08780b5a7e386b53969be7ed290bc814fea4",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_strong_short_of_prefix":
                ("Step4PR333Expected.M48FixedPrefixBridge.StrongShort",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48M25Bridge.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_common_quotient_of_fixed_prefix":
                ("Step4PR333Expected.M48FixedPrefixBridge.CommonQuotient",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48M25Bridge.lean"),
        },
    },
    'continuation-m34-word-assembly': {'owner': 'M34-FINITE-ARCHIVE',
         'attributed': True,
         'expected_file': 'M34WordAssemblyExpected',
         'expected_parent': 'b9ff3d4ddb2ce8706689f05b5812da62e90be1a5',
         'expected_freeze': '7f429a6ce0dbf714b426f78a8b1d91bc7866237b',
         'expected_blob': 'fadcb8b38347c4c368f4c061273e1df62d3caf32',
         'expected_provenance': 'M34_FINITE_INDEPENDENT_STATEMENTS',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssemblyDefs.lean': 'd0c6591ab04345136c120cfe08a1e8a43768b253',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean': 'c3267ba935508c9e622f00fffa7d697dd7a34641'},
         'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_decode_append': ('Step4PR333Expected.M34WordAssembly.AppendDecode',
                                                                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_decode_same': ('Step4PR333Expected.M34WordAssembly.SameIndexDecode',
                                                                                               'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_decode_other': ('Step4PR333Expected.M34WordAssembly.OtherIndexDecode',
                                                                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_assemble_words': ('Step4PR333Expected.M34WordAssembly.Assemble',
                                                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_constant_word_price': ('Step4PR333Expected.M34WordAssembly.ConstantPrice',
                                                                                                       'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_integer_vacuum_price': ('Step4PR333Expected.M34WordAssembly.IntegerVacuumPrice',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_letter_scalar': ('Step4PR333Expected.M34WordAssembly.ScalarLetterPrice',
                                                                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean')}},
    'continuation-m35-finite-orbit-average': {'owner': 'M35-FINITE-ARCHIVE',
         'attributed': False,
         'expected_file': 'M35OrbitAverageCoreExpected',
         'expected_parent': 'b4c2cd31169424e500426b5a0a8927bf68f38fea',
         'expected_freeze': 'f1eeb25cddfcabb6b72907e7028c068ef909bef7',
         'expected_blob': '5139781c7780ad3812f90e14724044b7911167e6',
         'expected_provenance': 'M35_FINITE_INDEPENDENT_STATEMENTS',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCoreDefs.lean': '5af94ce94cb2da71a91bc986910c838bed8cbdab',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean': 'e9469fa3c619834129db65058b383af0160e285f'},
         'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_projection_unitary_transport': ('Step4PR333Expected.M35OrbitAverageCore.ProjectionTransport',
                                                                                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_orbit_proj_transport': ('Step4PR333Expected.M35OrbitAverageCore.OrbitTransport',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_orbit_mean_commutes': ('Step4PR333Expected.M35OrbitAverageCore.MeanCommutes',
                                                                                                       'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_orbit_mean_symmetric': ('Step4PR333Expected.M35OrbitAverageCore.MeanSymmetric',
                                                                                                        'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_orbit_mean_energy': ('Step4PR333Expected.M35OrbitAverageCore.MeanEnergy',
                                                                                                     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean')}},
    'continuation-m34-saturation-core': {'owner': 'M34-FINITE-ARCHIVE',
         'attributed': True,
         'expected_file': 'M34SaturationCoreExpected',
         'expected_parent': '120632b82f56db4f910e65e4470594f0ed75b7e6',
         'expected_freeze': '9b8ae7d5bbe9bfb1141b669028a967d2007279bc',
         'expected_blob': 'ab946f7617b8cbc86ee550b8640370684164008b',
         'expected_provenance': 'M34_FINITE_INDEPENDENT_STATEMENTS',
         'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCoreDefs.lean': 'a81e399d9de3cf6146625157434b761eddf6bc5d',
                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean': '2bb4ec169ccd4697af09a408904bfbd3ecd9f28f'},
         'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_sat_diagonal': ('Step4PR333Expected.M34SaturationCore.DiagonalSaturates',
                                                                                                'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_sat_integral_transport': ('Step4PR333Expected.M34SaturationCore.TransportSaturation',
                                                                                                          'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_multiplier_sq_product': ('Step4PR333Expected.M34SaturationCore.MultiplierDeterminants',
                                                                                                         'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean'),
                   'Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_index_product_of_local_prices': ('Step4PR333Expected.M34SaturationCore.FiniteIndexProduct',
                                                                                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean')}},
    "continuation-st28-actual-height-attributed": {
        "owner": "ST28-ACTUAL-HEIGHT",
        "attributed": True,
        "expected_parent": "087629a6e864ba2cbc4e094ee2a41d905c6781a0",
        "expected_freeze": "0d1d3bd4133cda1d5068c39e28465d9404ce531c",
        "expected_file": "ST28ActualHeightExpected",
        "expected_blob": "63b1087f85608d4279c0aa2f9a0636ce156dea89",
        "expected_provenance": "ST28_SECTION_3_ACTUAL_HEIGHT_AND_LABELLED_NORMALIZERS",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28ActualHeight.lean":
                "88e020c1c6772caa67fb0a2efe427e61c22eb0c2",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.st28_heightLe_of_pointwise_pow_eq":
                ("Step4PR333Expected.ST28ActualHeight.RootDivision",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28ActualHeight.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.st28_labelled_normalizer_height":
                ("Step4PR333Expected.ST28ActualHeight.LabelledNormalizer",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28ActualHeight.lean"),
        },
    },
    "continuation-m33-vacuum-source-attributed": {
        "owner": "M33-VACUUM-SOURCE",
        "attributed": True,
        "expected_file": "M33VacuumSourceExpected",
        "expected_parent": "141502663bb3dd3c072c4150b2b5b59c21a46b8e",
        "expected_freeze": "90f7ef2697a73d6d64a8d00d9cceb3acf184c7d3",
        "expected_blob": "e0df1170af7b54455691a0ff4b87ac1c55b7b477",
        "expected_provenance": "M33_ARCHIVED_ACTUAL_SUPPORT_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSourceDefs.lean":
                "92f7ae98d2acea1aab664076cb38398d0ae6d06c",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean":
                "faec8578ea07674ff57d0699c4b96085a05d9376",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_vacuum_even_index":
                ("Step4PR333Expected.M33VacuumSource.EvenMultiplier",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_inverse_index_equal":
                ("Step4PR333Expected.M33VacuumSource.InverseIndex",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_cosetRep_mk":
                ("Step4PR333Expected.M33VacuumSource.ChosenRepresentative",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_local_coset_tuple_injective":
                ("Step4PR333Expected.M33VacuumSource.LocalCosetInjection",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_identity_rep_mem_Kf":
                ("Step4PR333Expected.M33VacuumSource.IdentityIntegral",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_identity_rep_levelOf":
                ("Step4PR333Expected.M33VacuumSource.IdentityReductionLevel",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_identity_vacuum_norm":
                ("Step4PR333Expected.M33VacuumSource.IdentityVacuumNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean"),
        },
    },
    "continuation-m33-actual-chain-attributed": {
        "owner": "M33-ACTUAL-CHAIN",
        "attributed": True,
        "expected_file": "M33ActualChainExpected",
        "expected_parent": "90f7ef2697a73d6d64a8d00d9cceb3acf184c7d3",
        "expected_freeze": "136ec8f6863912815d9e220ae4d8fb7597eeac93",
        "expected_blob": "fbe17ecacea82b2601a86342e6fb25443c221179",
        "expected_provenance": "M33_ARCHIVED_ACTUAL_SUPPORT_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrowDefs.lean":
                "c5434b902026d98d99fd2823bbe5ceae28549fba",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean":
                "dd26f7c9750fd27bb3363aa0cf849475e483fcf2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean":
                "a5cc725e9847eb29d2ae2c1fdf560df73c25257f",
        },
        "roots": {
            "Data.m33_degree_rank_budget":
                ("Step4PR333Expected.M33ActualChain.RankBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean"),
            "Data.m33_first_arrow_ranks":
                ("Step4PR333Expected.M33ActualChain.FirstArrowRanks",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean"),
            "Data.m33_arrow_identity_mem_level":
                ("Step4PR333Expected.M33ActualChain.IdentityLevel",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean"),
            "Data.m33_arrow_identity_vacuum_norm":
                ("Step4PR333Expected.M33ActualChain.IdentityCoefficientNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean"),
            "Data.m33_first_arrow_pairing_candidate":
                ("Step4PR333Expected.M33ActualChain.FirstArrowPairing",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean"),
            "Data.m33_actual_chain_gram_candidate":
                ("Step4PR333Expected.M33ActualChain.ChainGram",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean"),
            "Data.m33_actual_chain_factors_candidate":
                ("Step4PR333Expected.M33ActualChain.ChainFactors",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean"),
        },
    },
    'continuation-m51-polar-attributed': {'owner': 'M51-POLAR',
     'attributed': True,
     'expected_file': 'M51PolarExpected',
     'expected_freeze': 'bcd136f128503ff26f818232fa2d4d323c538334',
     'expected_parent': 'd9f9d395eb6d2353385aa119096407e3290e10ff',
     'expected_blob': '2e72051fe875785f7ee8f8c5769fa71b432ccffc',
     'expected_provenance': 'M51_SECTIONS_2_4_AND_ORIGINAL_GWIN06_EXPECTED_STATEMENT',
     'source_blobs': {'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean': 'd1e2dbec6a94f9a41631a21de43517b826def0ce'},
     'roots': {'Zeta23.Step4Compression.Analytic.GWIN.m51_fixed_polar_moments': ('Step4PR333Expected.M51Polar.CommonRadius',
                                                                                 'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean'),
               'Zeta23.Step4Compression.Analytic.GWIN.m51_linear_window_of_polar': ('Step4PR333Expected.M51Polar.LinearWindow',
                                                                                    'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean'),
               'Zeta23.Step4Compression.Analytic.GWIN.m51_original_signed_window': ('Step4PR333Expected.M51Polar.GWIN06',
                                                                                    'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean')}},
    "continuation-m35-block-trace": {
        "owner": "M35-BLOCK-TRACE",
        "expected_file": "M35BlockTraceExpected",
        "expected_parent": "dce17a494d8dc3df5d38a504905971db6bb8ba00",
        "expected_freeze": "fb6ef6c17e2a13d26b75fc36f3d983b31166ebb6",
        "expected_blob": "0b81ca6daf679183437a38cc8c3706bb2b2478ef",
        "expected_provenance": "M35_ARCHIVED_FINITE_BLOCK_TRACE_SEPARATELY_FROZEN",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverDefs.lean":
                "07b058a96e2769664232ffc64f5780eadfdf09f3",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean":
                "c0bf3dba10ab1688b4d409963ed23a324eeace85",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean":
                "a595f938dd9f292a551da7c8455088b035d74d32",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_invariant_trace":
                ("Step4PR333Expected.M35BlockTrace.InvariantTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_mask_trace":
                ("Step4PR333Expected.M35BlockTrace.MaskTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_rayleigh_dimension":
                ("Step4PR333Expected.M35BlockTrace.SeparatedRayleighDimension",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_repeated_count":
                ("Step4PR333Expected.M35BlockTrace.RepeatedCount",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_threshold_equiv":
                ("Step4PR333Expected.M35BlockTrace.ThresholdEquivalence",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_quartic_to_quadratic":
                ("Step4PR333Expected.M35BlockTrace.QuarticToQuadratic",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_coordinate_support":
                ("Step4PR333Expected.M35BlockTrace.CoordinateSupport",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_diagonal_tail":
                ("Step4PR333Expected.M35BlockTrace.StrictTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_copy_trace":
                ("Step4PR333Expected.M35BlockTrace.CopyTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean"),
        },
    },
    "continuation-m43-basis-evaluation": {
        "owner": "M43-BASIS-EVALUATION",
        "expected_file": "M43BasisEvaluationExpected",
        "expected_parent": "f81ccf92b96c30ed2e0e21a7772a6aadd20c77f8",
        "expected_freeze": "21129142de763148e658d712121f2a2fd67011de",
        "expected_blob": "f85cf2d215d234d9f1012233eaa5d083f3b3126d",
        "expected_provenance": "M43_BASIS_EVALUATION_ARCHIVE_SEPARATE_FREEZE",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasis.lean":
                "3ad9408aec364ccaf30819a79b2fc264857ebb60",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_basis_apply":
                ("Step4PR333Expected.M43BasisEvaluation.BasisEvaluation",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasis.lean"),
        },
    },
    "continuation-m43-common-basis": {
        "owner": "M43-COMMON-BASIS",
        "expected_file": "M43CommonBasisExpected",
        "expected_parent": "71400d7f3bf7c88bca6b73d0ce6b404f98921050",
        "expected_freeze": "dce17a494d8dc3df5d38a504905971db6bb8ba00",
        "expected_blob": "fe58650b5292cfb71810e75e5dd50a4fcbd0c603",
        "expected_provenance": "M43_COMMON_BASIS_ARCHIVE_SEPARATE_FREEZE",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisDefs.lean":
                "ae16fe458d3fc8a09be3cae47b1ce530ce54e842",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean":
                "ad8dbbb72dad8d3f788d2336877410f7bb9a9124",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_vectors_orthonormal":
                ("Step4PR333Expected.M43CommonBasis.OrthonormalVectors",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_vectors_span":
                ("Step4PR333Expected.M43CommonBasis.SpanningVectors",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_vector_eigen":
                ("Step4PR333Expected.M43CommonBasis.Eigenvector",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_vector_block_entry":
                ("Step4PR333Expected.M43CommonBasis.RepeatedMatrixEntry",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean"),
        },
    },
    "continuation-m43-finite-coordinates": {
        "owner": "M43-FINITE-COORDINATES",
        "expected_file": "M43CoordinateExpected",
        "expected_parent": "42a7652f65de5646780309683254c2c47604aea1",
        "expected_freeze": "71400d7f3bf7c88bca6b73d0ce6b404f98921050",
        "expected_blob": "08780c4fee9096e22814062364406787ea495995",
        "expected_provenance": "M43_ARCHIVED_COORDINATE_STATEMENTS_SEPARATELY_FROZEN",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CoordinateDefs.lean":
                "22ef4aa42371a43bab4a29f74e3236d4294bd992",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean":
                "1bbab4ee3bcc4caefe54a1d38ca60d366d8376a1",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_coord_apply":
                ("Step4PR333Expected.M43Coordinate.CoordinateApply",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_coord_inner":
                ("Step4PR333Expected.M43Coordinate.CoordinateInner",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_coord_norm":
                ("Step4PR333Expected.M43Coordinate.CoordinateNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_entry":
                ("Step4PR333Expected.M43Coordinate.MatrixEntry",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_action":
                ("Step4PR333Expected.M43Coordinate.MatrixAction",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_mul":
                ("Step4PR333Expected.M43Coordinate.MatrixProduct",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_one":
                ("Step4PR333Expected.M43Coordinate.MatrixIdentity",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_adjoint":
                ("Step4PR333Expected.M43Coordinate.MatrixAdjoint",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_rep_inverse":
                ("Step4PR333Expected.M43Coordinate.InverseAction",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_rep_adjoint":
                ("Step4PR333Expected.M43Coordinate.AdjointAction",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_unitary":
                ("Step4PR333Expected.M43Coordinate.MatrixUnitary",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_projection":
                ("Step4PR333Expected.M43Coordinate.ProjectionRange",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_mask":
                ("Step4PR333Expected.M43Coordinate.ProjectionMask",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_irreducible":
                ("Step4PR333Expected.M43Coordinate.CoordinatesIrreducible",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_inequivalent":
                ("Step4PR333Expected.M43Coordinate.CoordinatesInequivalent",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_matrix_eigen_diagonal":
                ("Step4PR333Expected.M43Coordinate.EigenDiagonal",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_diagonal_energy":
                ("Step4PR333Expected.M43Coordinate.DiagonalEnergy",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean"),
        },
    },
    "continuation-m43-eigencopy-grouping": {
        "owner": "M43-EIGENCOPY-GROUPING",
        "expected_file": "M43EigenGroupingExpected",
        "expected_parent": "84a63d907d4d2dba189c5e991a40559fbb9cb175",
        "expected_freeze": "42a7652f65de5646780309683254c2c47604aea1",
        "expected_blob": "eb9a01b48e3efa9162f1d7768ef5a89e8afcb468",
        "expected_provenance": "M43_ARCHIVED_EIGENCOPY_STATEMENTS_SEPARATELY_FROZEN",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean":
                "7564810bbb6ff625e2ed365113f4331140599b32",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean":
                "c2db097224b50ae4695931a7c710e2c1897202b0",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Intertwiners.lean":
                "8f5775435011fc0de9a266ebdeb152b47756f083",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Grouping.lean":
                "03b87f2f891a785ea68096917799039499ca927a",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_choose_eigencopy":
                ("Step4PR333Expected.M43EigenGrouping.ChooseEigencopy",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_residual_mean_invariant":
                ("Step4PR333Expected.M43EigenGrouping.PreserveResidual",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_split_eigencopies":
                ("Step4PR333Expected.M43EigenGrouping.SplitEigencopies",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_restricted_irreducible":
                ("Step4PR333Expected.M43EigenGrouping.RestrictedIrreducible",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_intertwiner_gram_scalar":
                ("Step4PR333Expected.M43EigenGrouping.IntertwinerGram",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Intertwiners.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_unitary_intertwiner":
                ("Step4PR333Expected.M43EigenGrouping.UnitaryIntertwiner",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Intertwiners.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m43_group_copies":
                ("Step4PR333Expected.M43EigenGrouping.GroupCopies",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Grouping.lean"),
        },
    },
    "continuation-m50-population-attributed": {
        "owner": "M50-POPULATION",
        "attributed": True,
        "expected_file": "M50PopulationExpected",
        "expected_parent": "f8e70d7a1993430c49be9b975262847db3e6f066",
        "expected_freeze": "68d28ad7d0804496596c9e597274c3f9ffa41811",
        "expected_blob": "60cd3c12f80cddf401163ece97d5257d4f73fe10",
        "expected_provenance": "M50_ARCHIVED_CONDITIONAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean":
                "739da316cfad247c785018c9bb8e16fac9daf2f2",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean":
                "de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean":
                "346e08780b5a7e386b53969be7ed290bc814fea4",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Downstream.lean":
                "4a5bebeff81ae0843049dfce6aefce1f57b40d57",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Population.lean":
                "a0d64f9b6dfb2726cace7a94660363ce6274d360",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean":
                "622cf4d75026d18241279e8eeee6946145d0c228",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean":
                "45f3e4d58249897874cc4c373b4dee928d8efac6",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_parameter_balanced":
                ("Step4PR333Expected.M50Population.ParameterBalanced",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_allowed_tolerance":
                ("Step4PR333Expected.M50Population.AllowedTolerance",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_selector_free_targets":
                ("Step4PR333Expected.M50Population.SelectorFreeTargets",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_population_targets":
                ("Step4PR333Expected.M50Population.PopulationTargets",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_six_of_tagged":
                ("Step4PR333Expected.M50Population.SixOfTagged",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean"),
        },
    },
    "continuation-m50-tagged-selector-attributed": {
        "owner": "M50-TAGGED",
        "attributed": True,
        "expected_file": "M50TaggedSelectorExpected",
        "expected_parent": "0bd9f4d3d416c3f18cb5b819661f10ca8bea027c",
        "expected_freeze": "c32667490613396a2408cee65f7b227429c5d9aa",
        "expected_blob": "de541b3f1a02601dae50012ec42c471fa6be8c68",
        "expected_provenance": "M50_ARCHIVED_CONDITIONAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRatesData.lean":
                "44cb993fee5b91568d5531dd0755c442929246cf",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorData.lean":
                "c88e10086169db8639a91f2545cea1d6c276eece",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean":
                "160301889920adffc47bfa6f3bcf861c9742967f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean":
                "0ec07d7539663fcd8cb77249ae30edf42b6bfa38",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean":
                "5fa080fb3294226e35ddcc8ff42a690b83e2ccca",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean":
                "313d3d67d2bb07f80d5f8c978682eb8506b77534",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean":
                "de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean":
                "346e08780b5a7e386b53969be7ed290bc814fea4",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean":
                "622cf4d75026d18241279e8eeee6946145d0c228",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean":
                "45f3e4d58249897874cc4c373b4dee928d8efac6",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_schur_price":
                ("Step4PR333Expected.M50TaggedSelector.SchurPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_quotient_receipt":
                ("Step4PR333Expected.M50TaggedSelector.QuotientReceipt",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_tagged_wide":
                ("Step4PR333Expected.M50TaggedSelector.TaggedWide",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_tagged_exact_budget":
                ("Step4PR333Expected.M50TaggedSelector.ExactBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_aggregate_of_tagged":
                ("Step4PR333Expected.M50TaggedSelector.AggregateOfTagged",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_full_of_tagged":
                ("Step4PR333Expected.M50TaggedSelector.FullOfTagged",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_relaxed_zero_of_tagged":
                ("Step4PR333Expected.M50TaggedSelector.RelaxedPower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_tagged_rate":
                ("Step4PR333Expected.M50TaggedSelector.TaggedRate",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_wide_rates":
                ("Step4PR333Expected.M50TaggedSelector.WideRates",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_restricted_of_signed":
                ("Step4PR333Expected.M50TaggedSelector.RestrictedOfSigned",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_selector_at_of_restricted":
                ("Step4PR333Expected.M50TaggedSelector.SelectorAtOfRestricted",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_schedule_of_restricted":
                ("Step4PR333Expected.M50TaggedSelector.ScheduleOfRestricted",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_schedule_of_all_wide":
                ("Step4PR333Expected.M50TaggedSelector.ScheduleOfAllWide",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_upper_at_epsilon":
                ("Step4PR333Expected.M50TaggedSelector.UpperAtEpsilon",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_parameter_tolerance":
                ("Step4PR333Expected.M50TaggedSelector.ParameterTolerance",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
        },
    },
    "continuation-m50-wide-rebase-attributed": {
        "owner": "M50-WIDE",
        "attributed": True,
        "expected_file": "M50WideRebaseExpected",
        "expected_parent": "c89d300932dbf82b90c2f46c100435cd5add6e50",
        "expected_freeze": "38807d33841ed5e53e94a68f69f76cea53727f98",
        "expected_blob": "746f061c0a6b5b8f3fcafa71d4aa5900cd976ab5",
        "expected_provenance": "M50_ARCHIVED_CONDITIONAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean":
                "2bb627cf1c4564375dd7a91f57215d9cb8354d15",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean":
                "f92982aa8d2e17bb78a36ec752ff9fa68dccbe62",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean":
                "570d46030a535f27395e3765dae3dc0fbbdd1b0f",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean":
                "de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean":
                "622cf4d75026d18241279e8eeee6946145d0c228",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean":
                "45f3e4d58249897874cc4c373b4dee928d8efac6",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_valid_rebase_wide":
                ("Step4PR333Expected.M50WideRebase.FullRebaseInterval",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_wide_first_scale_exists":
                ("Step4PR333Expected.M50WideRebase.FirstScaleExists",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_uniform_of_wide":
                ("Step4PR333Expected.M50WideRebase.ProjectsToUniform",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_paid_residual":
                ("Step4PR333Expected.M50WideRebase.PaidResidual",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_paid_residual_exact":
                ("Step4PR333Expected.M50WideRebase.PaidResidualExact",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean"),
        },
    },
    "continuation-m34-smith-word-attributed": {
        "owner": "M34-SMITH-WORD",
        "attributed": True,
        "expected_file": "M34SmithWordExpected",
        "expected_parent": "974e38560840080cec8d7992ce6ecea2c592df99",
        "expected_freeze": "3600c17a1370d5dcbf62aec1bdd65ba4df650a25",
        "expected_blob": "6776606cf44b31c22aeaffa55a1b85e81bc5cab0",
        "expected_provenance": "M34_ARCHIVED_SMITH_WORD_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWordDefs.lean":
                "3ec7d00ceeafceffb52ec27eca1002ec344bf0ba",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean":
                "43586cdb32fbc03d4a1401a84c7491174f065860",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_smith_units":
                ("Step4PR333Expected.M34SmithWord.SmithUnits",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_uniformizer_valuation":
                ("Step4PR333Expected.M34SmithWord.UniformizerValuation",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_smith_powers":
                ("Step4PR333Expected.M34SmithWord.SmithPowers",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_diag_atom_mem":
                ("Step4PR333Expected.M34SmithWord.AtomMembership",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_atom_word_spec":
                ("Step4PR333Expected.M34SmithWord.AtomWordSpec",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_diagonal_steps":
                ("Step4PR333Expected.M34SmithWord.DiagonalSteps",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_smith_word":
                ("Step4PR333Expected.M34SmithWord.SmithWord",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_word":
                ("Step4PR333Expected.M34SmithWord.LocalWord",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean"),
        },
    },
    "continuation-m33-ordered-triangle-attributed": {
        "owner": "M33-ORDERED-TRIANGLE",
        "attributed": True,
        "expected_file": "M33OrderedTriangleExpected",
        "expected_parent": "089d6550692a1bdd17ea853340566b732964bddf",
        "expected_freeze": "bf5b0f89628142c0dd63de84c9cee576771b80b2",
        "expected_blob": "ecf07a2203c55a4b00181f9d57d3b6ea65678704",
        "expected_provenance": "M33_ARCHIVED_ORDERED_TRIANGLE_SEPARATELY_STATED",
        "expected_notation_scope_repair": {
            "parent": "6a3ceee938dfd1dc1e2486640418c83c9d0f2091",
            "freeze": "3db5b4c6690600a24a8f5cbb805f51e1983bd9f2",
            "blob": "9a65b7436c9c18b71b4027ae4fe208d30f723599",
        },
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean":
                "6d76e44716c635980bf2da8e1007f7b494d983d8",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean":
                "9a2fdabe4db6a778ef92131e258e211e5c198757",
        },
        "roots": {
            "IsTriangle.m33_first_gram_exists":
                ("Step4PR333Expected.M33OrderedTriangle.FirstGram",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean"),
            "IsTriangle.m33_inner_weightedChain_ordered":
                ("Step4PR333Expected.M33OrderedTriangle.OrderedChain",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean"),
            "IsTriangle.m33_first_gram_family":
                ("Step4PR333Expected.M33OrderedTriangle.FirstGramFamily",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean"),
        },
    },
    "continuation-m34-local-letters-attributed": {
        "owner": "M34-LOCAL-LETTERS",
        "attributed": True,
        "expected_file": "M34LocalLettersCompactExpected",
        "expected_parent": "3ccb46ef61fddf65587ca01aa7d1833bd8133ae0",
        "expected_freeze": "00b27deb323cb2d5d04caa4d7c5ac9f84db1613c",
        "expected_blob": "4e14aa42851b3380896628d22992f6827693e252",
        "expected_provenance": "M34_ARCHIVED_LOCAL_LETTERS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLettersDefs.lean":
                "15b21afd5edaadb484f43d5d30f8a77c1ae18bc6",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean":
                "ea37df772eea5419252e625e308ddce415c95801",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_letter_card":
                ("Step4PR333Expected.M34LocalLetters.LocalLetterCard",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_transpose_mem_Kw":
                ("Step4PR333Expected.M34LocalLetters.TransposeIntegral",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_transpose_mul_inv":
                ("Step4PR333Expected.M34LocalLetters.TransposeMulInv",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_line_generator":
                ("Step4PR333Expected.M34LocalLetters.LineGenerator",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_signed_step_rep":
                ("Step4PR333Expected.M34LocalLetters.SignedStepRep",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_signed_step_left":
                ("Step4PR333Expected.M34LocalLetters.SignedStepLeft",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_local_normalize":
                ("Step4PR333Expected.M34LocalLetters.LocalNormalize",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean"),
        },
    },
    "continuation-m35-metric-core-attributed": {
        "owner": "M35-CONDITIONAL-METRIC",
        "attributed": True,
        "expected_file": "M35MetricCoreExpected",
        "expected_parent": "afe70b4a8b1a4240a654270103242cf572646d1f",
        "expected_freeze": "b7a0759cf3b15ad3b4abd44a873672f3beb4a74d",
        "expected_blob": "d537701741f241bd8d38976debda921d931b9b8f",
        "expected_provenance": "M35_ARCHIVED_CONDITIONAL_METRIC_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCoreDefs.lean":
                "ed43f3e9774899d8963307e9afc55b2ecbc28d93",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean":
                "7a36543eaf98df7326f2affec0c52eec446cfec2",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_one_sub_pow":
                ("Step4PR333Expected.M35MetricCore.OneSubPow",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_product_error_price":
                ("Step4PR333Expected.M35MetricCore.ProductErrorPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_ordered_perturbation":
                ("Step4PR333Expected.M35MetricCore.OrderedPerturbation",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_pairing_error":
                ("Step4PR333Expected.M35MetricCore.PairingError",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_norm_price":
                ("Step4PR333Expected.M35MetricCore.NormPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_positive_metric_of_pairing":
                ("Step4PR333Expected.M35MetricCore.PositiveMetricOfPairing",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_metric_positive_scale":
                ("Step4PR333Expected.M35MetricCore.PositiveScale",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean"),
        },
    },
    "continuation-m42-actual-trace-attributed": {
        "owner": "M42-ACTUAL-DATA-TRACE",
        "attributed": True,
        "expected_file": "M42ActualTraceExpected",
        "expected_parent": "ea78b9eccc1493debd44faa0a3ba1fe09107b978",
        "expected_freeze": "cedfefc44d39b375f9ee96e56734bd420ac0dfea",
        "expected_blob": "360a5bef5edc9092eb22067d6aeb81719aa3cb3c",
        "expected_projection_scalar_repair": {
            "parent": "b5881995fa6290bbf10d7aab67729af50a20bf53",
            "freeze": "ba6b300a228ed5e414dc4a1b651981a4898660e0",
            "blob": "4670cf084e9dc073bdab966df991eac222f581b2",
        },
        "expected_actual_trace_carrier_repair": {
            "parent": "a57a2a3b257025e154ee77ca219aff782bb6de00",
            "freeze": "494d37f8d5aafe6e5fc993d31e0de8a84a1d245d",
            "blob": "7fd4f3b47307bda581e71fb655b90d781faee5eb",
        },
        "expected_provenance": "M42_M47_ARCHIVE_ACTUAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean":
                "f14b32fc558491161d7adbc8c36cd935cce964dd",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean":
                "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Data.m42_unramified_trace_candidate":
                ("Step4PR333Expected.M42ActualTrace.UnramifiedTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean"),
            "Data.m42_actual_range_loss":
                ("Step4PR333Expected.M42ActualTrace.RamifiedRangeLoss",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean"),
            "Data.m42_actual_trace_candidate":
                ("Step4PR333Expected.M42ActualTrace.RamifiedTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean"),
        },
    },
    "continuation-m42-m35-petersson-attributed": {
        "owner": "M42-M35-ACTUAL-PETERSSON",
        "attributed": True,
        "expected_file": "M42M35PeterssonExpected",
        "expected_parent": "848dea6706c08bf0d2048fc3078d0fdad6f039f9",
        "expected_freeze": "109b42daa50ecdcfc172586b0667a75a0d5d022f",
        "expected_blob": "bcc06fc640876a8738352e0304eeea8455f842f1",
        "expected_provenance": "M42_M35_EXACT_ARCHIVED_PETERSSON_RECEIPT",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean":
                "5f4e02d7dae81ad11f0c8611d9497ad10d57747f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42M35Bridge.lean":
                "617e76a8fdac617994586bbf08d958127b8cc37e",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean":
                "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Data.m42_actual_petersson_half_candidate":
                ("Step4PR333Expected.M42M35Petersson.Bridge",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42M35Bridge.lean"),
        },
    },
    "continuation-m42-m47-actual-frame-attributed": {
        "owner": "M42-M47-ACTUAL-FRAME",
        "attributed": True,
        "expected_file": "M42M47ActualFrameExpected",
        "expected_parent": "d9f9d395eb6d2353385aa119096407e3290e10ff",
        "expected_freeze": "95299ce05b181868373b6b9179febf23e38ed4d9",
        "expected_blob": "5888af58ae6e1137493fc2778fbf4b4f09c19276",
        "expected_provenance": "M42_M47_ARCHIVE_FRAME_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean":
                "93224a841b920d3ae991793055cba76161249372",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean":
                "adae3858de5782e5ec212aa78179bb146aa4429c",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47RowPosTargets.lean":
                "dfa5e6054556758789579083512cbf5f1d9f34b7",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
        },
        "roots": {
            "Filling.Fits.m42_unramified_trace":
                ("Step4PR333Expected.M42M47ActualFrame.UnramifiedFillingTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean"),
            "Filling.Fits.m47_good_rank":
                ("Step4PR333Expected.M42M47ActualFrame.FillingGoodRangeRank",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean"),
            "Data.m47_actual_row_rank_candidate":
                ("Step4PR333Expected.M42M47ActualFrame.ActualRowRank",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean"),
            "Data.m47_actual_positive_row_candidate":
                ("Step4PR333Expected.M42M47ActualFrame.ActualRowPositive",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_rowdim_supplier_candidate":
                ("Step4PR333Expected.M42M47ActualFrame.S3RowPositive",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47RowPosTargets.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_rowdim_exact_covolume_supplier_candidate":
                ("Step4PR333Expected.M42M47ActualFrame.S34PlusRowPositive",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47RowPosTargets.lean"),
        },
    },
    "continuation-m42-m47-direct-s3-attributed": {
        "owner": "M47-DIRECT-S3",
        "attributed": True,
        "expected_file": "M47DirectS3Expected",
        "expected_parent": "cedfefc44d39b375f9ee96e56734bd420ac0dfea",
        "expected_freeze": "028402371cbe5fba39e040f7a0aa2fe96707cb22",
        "expected_blob": "ddddc1f5a1abe5e654485d8cd910e7575e410685",
        "expected_projection_scalar_repair": {
            "parent": "8cfd00d31335c2245e7e148036984d6c992c9657",
            "freeze": "74213cb6534e53bcd75730dcc9ccae3f508b567e",
            "blob": "3f5f3da013f1e27c2d6be43295419cc24c5f769d",
        },
        "expected_projection_instance_repair": {
            "parent": "f57748460f54631b937ad4310117279a0c1f4774",
            "freeze": "531faae994a6bea0d16e78673c311ff8249c953d",
            "blob": "adb0302c115fa90eb5a11ee51f56f13c9c453a11",
        },
        "expected_projection_range_repair": {
            "parent": "1260a2d650eac689f216aed7a8fb823ae9b88bb9",
            "freeze": "3ffb871e4e74268008d901d27a03b27a8cf54f80",
            "blob": "fcb6a94b6f0e03e52522d9d5a6ece531b8df7c96",
        },
        "expected_provenance": "M42_M47_ARCHIVE_ACTUAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralHalf.lean":
                "2c601bd291789f403dfdefdea0228b7fd3e00502",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean":
                "f282205c0eee9ef762385cf11f848b991660909a",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean":
                "2c55c0ac47ae55b9326411536199fc97cc956a98",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean":
                "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Data.m42_actual_half80_candidate":
                ("Step4PR333Expected.M47DirectS3.HalfSpectrum",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralHalf.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_rectangular_range":
                ("Step4PR333Expected.M47DirectS3.RectangularRange",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_matrix_psd_of_energy":
                ("Step4PR333Expected.M47DirectS3.MatrixPSD",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_matrix_average":
                ("Step4PR333Expected.M47DirectS3.MatrixAverage",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_matrix_coverage":
                ("Step4PR333Expected.M47DirectS3.MatrixCoverage",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Data.m47_direct_spectral_candidate":
                ("Step4PR333Expected.M47DirectS3.DataSpectralCoverage",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_direct_spectral_supplier_candidate":
                ("Step4PR333Expected.M47DirectS3.DirectSpectral",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectSpectral.lean"),
            "Data.m47_actual_distinct_gain_candidate":
                ("Step4PR333Expected.M47DirectS3.DistinctGain102",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
            "Data.m47_actual_distinct_gain103_candidate":
                ("Step4PR333Expected.M47DirectS3.DistinctGain103",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
            "Data.m47_row_ratio_six_candidate":
                ("Step4PR333Expected.M47DirectS3.RowRatioSix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
            "Data.m47_strong_selection_candidate":
                ("Step4PR333Expected.M47DirectS3.StrongSelection",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
            "Data.m47_exact_enough_candidate":
                ("Step4PR333Expected.M47DirectS3.DataExactEnough",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_direct_enough_supplier_candidate":
                ("Step4PR333Expected.M47DirectS3.DirectEnough",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean"),
        },
    },
    "continuation-m48-actual-prefix": {
        "owner": "M48-ACTUAL-STRONG-PREFIX",
        "attributed": True,
        "expected_file": "M48ActualPrefixExpected",
        "expected_parent": "498d7a54a6fbb7c4598e2cc7a76d8f7b826a3b85",
        "expected_freeze": "491629c5b0facfc6fb159c5ec79cfcba3027ee9f",
        "expected_blob": "7e1bfb1d149a77515e5a39fbafe0a68dbf7f18df",
        "expected_provenance": "M48_ARCHIVE_ACTUAL_PREFIX_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean":
                "2af2a15b16d81234e5446d9d85ee33d7ef6c1262",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24SourceRankTransport.lean":
                "36fa26f6271aea064edee01e3794a302eea87137",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_strong_prefix_of_normalization":
                ("Step4PR333Expected.M48ActualPrefix.StrongPrefix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean"),
        },
    },
    "continuation-m48-m49-tagged-handoff": {
        "owner": "M48-M49-TAGGED-HANDOFF",
        "attributed": True,
        "expected_file": "M48M49TaggedHandoffExpected",
        "expected_parent": "bb29bbc553caf811bd4f4702c8a128b7a3d0bd3b",
        "expected_freeze": "63fecdbd4f2901f8a9ba7d96536a43bc9be21465",
        "expected_blob": "65fea248070367fe4ef2d0a92debe84ac6464ffc",
        "expected_provenance": "M48_M49_ARCHIVE_TAGGED_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean":
                "bd261776a59f45ca22e8b73fa3a2cb0aa244ab4e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean":
                "99a55bf1ca8144b2239ae94120752a6fa6db3a6c",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean":
                "a1b1e85cf6615de9d09fe107b3e7c416fd937d57",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean":
                "f52bf87e21a24b5220fd5a7c83a6f64f6d5fc35b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean":
                "ce9b1ee430570979bb1613b634e5b3ab20cd562b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean":
                "21093f59bfc23150787c8129706bd3d9e1c4ebfe",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean":
                "abb91048fb319d8dc573ac740164aeac787d4c36",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_normalization_of_literal":
                ("Step4PR333Expected.M48M49TaggedHandoff.LiteralNormalization",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_scaled_range":
                ("Step4PR333Expected.M48M49TaggedHandoff.ScaledRange",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_short_witness":
                ("Step4PR333Expected.M48M49TaggedHandoff.ShortWitness",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_pruned_budget":
                ("Step4PR333Expected.M48M49TaggedHandoff.PrunedBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_exact_short_of_witness":
                ("Step4PR333Expected.M48M49TaggedHandoff.ExactShortOfWitness",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_exact_short_of_enough_normalization":
                ("Step4PR333Expected.M48M49TaggedHandoff.ExactShortOfEnough",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_old_cost_of_strong":
                ("Step4PR333Expected.M48M49TaggedHandoff.OldCostOfStrong",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_old_rank_of_strong":
                ("Step4PR333Expected.M48M49TaggedHandoff.OldRankOfStrong",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_exact_short_of_prefix":
                ("Step4PR333Expected.M48M49TaggedHandoff.ExactShortOfPrefix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_raw_main_height_abs":
                ("Step4PR333Expected.M48M49TaggedHandoff.MainHeightScale",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_completion_of_prefix":
                ("Step4PR333Expected.M48M49TaggedHandoff.CompletionOfPrefix",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_tagged_receipt":
                ("Step4PR333Expected.M48M49TaggedHandoff.TaggedReceipt",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_tagged_budget":
                ("Step4PR333Expected.M48M49TaggedHandoff.TaggedBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_remainder_eleven_half":
                ("Step4PR333Expected.M48M49TaggedHandoff.TaggedRemainder",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean"),
        },
    },
    "continuation-m49-fixed-height": {
        "owner": "M49-FIXED-HEIGHT",
        "attributed": True,
        "expected_file": "M49FixedHeightExpected",
        "expected_parent": "a95bf69f902c4332124b3e85b23f03e546d870a2",
        "expected_freeze": "4ad77b84935b7a943fe05d9c48a9c7aa7bc4ae07",
        "expected_blob": "aa06216bbf7c475111e449a42aa4928937dfdeac",
        "expected_notation_scope_repair": {
            "parent": "b4368b6559596be497b4c90c9bfc0528adac96a0",
            "freeze": "985644eaa40452f62d7bfdb056057c1baa328309",
            "blob": "7b3e8413383be1972218c881845a1cdb2cd62750",
        },
        "expected_provenance": "M49_ARCHIVE_HEIGHT_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean":
                "5a6c0c6ba7cde82eb1d1be0f31f9a1fbc59102e3",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean":
                "7107a8de2aae095721322a32944ac7c5ed6a340d",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean":
                "cc90a6e835b08acf2e19116155cd63c0cdc56c9d",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_complement_integral":
                ("M49FixedHeightExpected.ComplementIntegral",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_complement_norm":
                ("M49FixedHeightExpected.ComplementNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_defect_receipt":
                ("M49FixedHeightExpected.DefectReceipt",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_fixed_completion_exists":
                ("M49FixedHeightExpected.FixedCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_forward_height":
                ("M49FixedHeightExpected.ForwardHeight",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_full_covolume":
                ("M49FixedHeightExpected.FullCovolume",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_gamma_height":
                ("M49FixedHeightExpected.GammaHeight",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_gamma_nonzero":
                ("M49FixedHeightExpected.GammaNonzero",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_paired_lower":
                ("M49FixedHeightExpected.PairedLower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_pairing_integral":
                ("M49FixedHeightExpected.PairingIntegral",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_price_eighth":
                ("M49FixedHeightExpected.PriceEighth",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_price_quarter":
                ("M49FixedHeightExpected.PriceQuarter",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_recombine":
                ("M49FixedHeightExpected.Recombine",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_recombine_pair":
                ("M49FixedHeightExpected.RecombinePair",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_theta_injective":
                ("M49FixedHeightExpected.ThetaInjective",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_vol_nonzero":
                ("M49FixedHeightExpected.VolumeNonzero",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean"),
        },
    },
    "continuation-m53-actual-completion": {
        "owner": "M53-ACTUAL-COMPLETION",
        "attributed": True,
        "expected_file": "M53ActualCompletionExpected",
        "expected_parent": "f2aa5a562542d92ef3620f09491719f66f93e481",
        "expected_freeze": "1e9b3bffff8a881542eafcf80914b7f6f6962e7a",
        "expected_blob": "c334fa55fa12d21b1ed87e60d58da44c3199ee78",
        "expected_provenance": "M53_ARCHIVE_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean":
                "536623f648154c33783a70d633b55134857df06d",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53EmptyCompletion.lean":
                "e11fd2de544c2d462b2035e43157aa1e7fea1220",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_empty_fixed_completion":
                ("M53ActualCompletionExpected.EmptyFixedCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53EmptyCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_full_rank_lower":
                ("M53ActualCompletionExpected.FullRankLower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53EmptyCompletion.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_selected_period_completion":
                ("M53ActualCompletionExpected.NonemptyPeriodCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean"),
        },
    },
    "continuation-m53-tagged-handoff": {
        "owner": "M53-TAGGED-HANDOFF",
        "attributed": True,
        "expected_file": "M53HandoffExpected",
        "expected_parent": "acb9a6a3ae6d8b7ebf1bac40d7a83cdb6b3e7f23",
        "expected_freeze": "aa7bc58b271dc85b2e5a4b1a1ee3b76936bab4c8",
        "expected_blob": "d9a32aafa9e57c59f52a2cdeaa6bf7fb4c9c4e3e",
        "expected_provenance": "M53_ARCHIVE_HANDOFF_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean":
                "6447aab5656db259f554ebda2fc967cab9bdf84d",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_fixed_completion":
                ("Step4PR333Expected.M53Handoff.FixedCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_tagged_completion_of_prefix":
                ("Step4PR333Expected.M53Handoff.TaggedCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_remainder_of_tagged_prefix":
                ("Step4PR333Expected.M53Handoff.TaggedRemainder",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_lower_of_sharp_generators":
                ("Step4PR333Expected.M53Handoff.LowerOfSharpGenerators",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53Handoff.lean"),
        },
    },
    "continuation-m54-actual-scales": {
        "owner": "M54-ACTUAL-SCALES",
        "attributed": True,
        "expected_file": "M54ActualScalesExpected",
        "expected_parent": "f2aa5a562542d92ef3620f09491719f66f93e481",
        "expected_freeze": "a38dd575a34af7e67146d9f488d86ab25bb24b4d",
        "expected_blob": "60322413ffabda10bbfaf66e3163b82e5ff896f2",
        "expected_provenance": "M54_ARCHIVE_ACTUAL_SCALE_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean":
                "baa2c09a5e55c38f368b18efc920ee26bf74b426",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_data_clock":
                ("M54ActualScalesExpected.DataClock",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_actual_hook":
                ("M54ActualScalesExpected.ActualHook",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_square_cost_le":
                ("M54ActualScalesExpected.SquareCost",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_actual_price":
                ("M54ActualScalesExpected.ActualPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean"),
        },
    },
    "continuation-m54-sharp-handoff": {
        "owner": "M54-SHARP-HANDOFF",
        "attributed": True,
        "expected_file": "M54SharpHandoffExpected",
        "expected_parent": "7ba143ac087bd3659d45257cc792e5ae4557284b",
        "expected_freeze": "a1855b918456f7df009984508b9d68221baeeeb9",
        "expected_blob": "b6c3dda0203ca74802ee36e362e62c018919f371",
        "expected_provenance": "M54_ARCHIVE_FIXED_PREFIX_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean":
                "69869652149a2a8adbdd854da86a1c4831bd9fcb",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "466114461408e166953083b13767ae9bef76114e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean":
                "346e08780b5a7e386b53969be7ed290bc814fea4",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_fixed_sharp_completion":
                ("M54SharpHandoffExpected.FixedSharpCompletion",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_complement_norm":
                ("M54SharpHandoffExpected.ComplementNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_sharp_quotient_receipt":
                ("M54SharpHandoffExpected.SharpQuotientReceipt",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_sharp_paired_lower":
                ("M54SharpHandoffExpected.SharpPairedLower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_fixed_nearquadratic":
                ("M54SharpHandoffExpected.FixedNearquadratic",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54SharpHandoff.lean"),
        },
    },
    "continuation-m54-sharp-period": {
        "owner": "M54-SHARP-PERIOD",
        "attributed": True,
        "expected_file": "M54SharpPeriodExpected",
        "expected_parent": "2174b5cca6e5b0b430881828536065b58bc4c64f",
        "expected_freeze": "4e05818edbf8db989408918d21e3d44db9f33336",
        "expected_blob": "6e4fd78d752dc11f9445c565a587cf07ef352a30",
        "expected_provenance": "M54_ARCHIVE_FIXED_PREFIX_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean":
                "6ce89bd4bcb61ce2a14391c4a24fed4ab41ae72a",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_selected_period_completion_sharp":
                ("M54SharpPeriodExpected.SelectedPeriod",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean"),
        },
    },
    "continuation-m55-end-period-attributed": {
        "owner": "M55",
        "attributed": True,
        "expected_file": "M55EndPeriodSetExpected",
        "expected_parent": "748bccd98c44d38f6afa3c22d978c975e46348c0",
        "expected_freeze": "3e998ea43769584631594a7c4efa009636f586eb",
        "expected_blob": "ab613fdeecedeb864035d47a8b4ac83239e10c7e",
        "expected_provenance": "M55_ARCHIVE_ACTUAL_END_PERIOD_STATEMENTS_SEPARATELY_STATED",
        "source_archive": {
            "commit": "d966ea5bd32e961fd4b52b84568d68e7e29d9bd2",
            "blob": "65a30aa9c37e708fe348fb92ce98d39795c9d995",
        },
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55EndPeriodSet.lean":
                "2861b9785c7868cc891ad3042a0773b3b04f0610",
        },
        "roots": {
            "Data.m55_endPeriod_mem_labelled":
                ("M55EndPeriodSetExpected.Labelled",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55EndPeriodSet.lean"),
            "Data.m55_endPeriod_mem_set":
                ("M55EndPeriodSetExpected.PhaseClosed",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55EndPeriodSet.lean"),
        },
    },
    "continuation-m55-full-actual-attributed": {
        "owner": "M55",
        "attributed": True,
        "expected_file": "M55FullActualExpected",
        "expected_parent": "cacfc7f2cbc5863c8b14426527bbb0763fc246c4",
        "expected_freeze": "29462dc30fb9aefad56cfc76e8becda6598e352b",
        "expected_blob": "56ca3b45540d1aa40ac87451cc32f02ebae88bf8",
        "expected_provenance": "M55_ACTUAL_TRACE_WITH_SEPARATE_DEFINITION_AND_STATEMENT_FREEZES",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TraceDefinitions.lean":
                "a81db9bde7e8f4f0a32142be19d1d8e6cfa9d05e",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean":
                "096511f94679f7d09e15ea74083a4d8bd8b20b7d",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualInvariants.lean":
                "c91ec5c8bcbe38f254370fb0c3cc6edb953a7d20",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TwoSidedHandoff.lean":
                "b89e4c0d76091ce0356217c1f764d8864cb73abd",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55CountBudget.lean":
                "b4723cad7f5a93bee27122b27b987bea346c023b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualArchPrice.lean":
                "eaea77392af82f4a72e271a9e386f8884afd1342",
        },
        "roots": {
            "Data.m55_reach_invariant":
                ("M55FullActualExpected.ReachInvariant",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_terminal_phase":
                ("M55FullActualExpected.TerminalPhase",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_actual_labelled_trace":
                ("M55FullActualExpected.ActualLabelledTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_trace_of_labelled":
                ("M55FullActualExpected.TraceOfLabelled",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_actual_trace":
                ("M55FullActualExpected.ActualTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_terminal_test":
                ("M55FullActualExpected.TerminalTest",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_actual_trace_all_tests":
                ("M55FullActualExpected.ActualTraceAllTests",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55UniversalEndTrace.lean"),
            "Data.m55_local_invariant_supply":
                ("M55FullActualExpected.LocalInvariantSupply",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualInvariants.lean"),
            "Data.m55_branching_price":
                ("M55FullActualExpected.BranchingPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualInvariants.lean"),
            "Data.m55_arch_invariant_supply":
                ("M55FullActualExpected.ArchInvariantSupply",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualInvariants.lean"),
            "Data.m55_fixed_trace_local":
                ("M55FullActualExpected.FixedTraceLocal",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TwoSidedHandoff.lean"),
            "Data.m55_arch_of_fixed_trace":
                ("M55FullActualExpected.ArchOfFixedTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TwoSidedHandoff.lean"),
            "Data.m55_two_sided_trace":
                ("M55FullActualExpected.TwoSidedTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55TwoSidedHandoff.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_actual_count_bound":
                ("M55FullActualExpected.ActualCountBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55CountBudget.lean"),
            "Data.m55_actual_tuple_cap":
                ("M55FullActualExpected.ActualTupleCap",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualArchPrice.lean"),
            "Data.m55_actual_class_cap":
                ("M55FullActualExpected.ActualClassCap",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualArchPrice.lean"),
            "Data.m55_arch_full_price_of_trace":
                ("M55FullActualExpected.ArchFullPriceOfTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualArchPrice.lean"),
        },
    },
    "continuation-rh2-continuum-center": {
        "owner": "RH2",
        "expected_parent": "d9f9d395eb6d2353385aa119096407e3290e10ff",
        "expected_freeze": "58f40daa8b1fb395443f42eb51772ad63a755564",
        "expected_file": "RationalCutoffContinuumExpected",
        "expected_blob": "8f0929999439361143a41c052e489eea9ce24fd0",
        "expected_provenance": "RH2_SECTION_3_INDEPENDENT_CONTINUUM_CENTER_STATEMENT",
        "source_blobs": {
            "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffContinuum.lean":
                "82460ea9706b832c4877a085c97a2871176849fa",
        },
        "roots": {
            "Zeta23.Step4Compression.Native.DirectSampling.rh2_continuum_center_exchange":
                ("Step4PR333Expected.RationalCutoffContinuum.ContinuumExchange",
                 "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffContinuum.lean"),
        },
    },
    "continuation-rh2-rational-centering": {
        "owner": "RH2",
        "expected_parent": "d9f9d395eb6d2353385aa119096407e3290e10ff",
        "expected_freeze": "9d863e37156c831efcc04e3c857a1a102fb81ebd",
        "expected_file": "RationalCutoffCenteringExpected",
        "expected_blob": "3eabbb67f2abad3096db1a0c3fd880d600b22308",
        "expected_provenance": "RH2_SECTION_3_INDEPENDENT_FINITE_CENTERING_STATEMENTS",
        "source_blobs": {
            "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffCentering.lean":
                "9f6ab1e09702ca4c3755638395300da3739ff23a",
        },
        "roots": {
            "Zeta23.Step4Compression.Native.DirectSampling.rh2_divisor_center_exchange":
                ("Step4PR333Expected.RationalCutoffCentering.DivisorExchange",
                 "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffCentering.lean"),
            "Zeta23.Step4Compression.Native.DirectSampling.rh2_moebius_center_discretization":
                ("Step4PR333Expected.RationalCutoffCentering.FloorPayment",
                 "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffCentering.lean"),
            "Zeta23.Step4Compression.Native.DirectSampling.rh2_log_center_error":
                ("Step4PR333Expected.RationalCutoffCentering.LogPayment",
                 "Zeta23/Step4Compression/Native/DirectSampling/RationalCutoffCentering.lean"),
        },
    },
    "continuation-st28-height-root": {
        "owner": "ST28",
        "expected_parent": "d9f9d395eb6d2353385aa119096407e3290e10ff",
        "expected_freeze": "f11b5b44fe2d6ae507fe507b37eca7cfe4df3ce1",
        "expected_file": "ST28HeightRootExpected",
        "expected_blob": "7a8657bc61e2631bf75e1e3ddf7ef4c76433d986",
        "expected_provenance": "ST28_SECTION_3_INDEPENDENT_HEIGHT_WITNESS_STATEMENT",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28HeightRoot.lean":
                "8e21d0a5ef2ab3f0bb8df6de774fa131804d6f32",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.st28_height_witness_root":
                ("Step4PR333Expected.ST28HeightRoot.WitnessRoot",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28HeightRoot.lean"),
        },
    },
    "continuation-st31-weyl-denominator": {
        "owner": "ST31",
        "expected_parent": "d9f9d395eb6d2353385aa119096407e3290e10ff",
        "expected_freeze": "3699716456053756a5298acf24c4ef8f38fe2457",
        "expected_file": "ST31WeylDenominatorExpected",
        "expected_blob": "e5a04356eb2d87527a5d3ef799759120cb42564d",
        "expected_provenance": "ST31_SECTION_2_2_INDEPENDENT_FINITE_STATEMENTS",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST31WeylDenominator.lean":
                "30f0c90e09c6956854540a5228793e30ca771264",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.st31_divide_scaled_identity":
                ("Step4PR333Expected.ST31WeylDenominator.DivideScaledIdentity",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST31WeylDenominator.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.st31_weighted_fock_scale":
                ("Step4PR333Expected.ST31WeylDenominator.WeightedFockScale",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST31WeylDenominator.lean"),
        },
    },
    "continuation-m42-frame": {
        "owner": "M42",
        "expected_freeze": "f79f865e2b8a7e143df25d5d54502c15a4a32b16",
        "expected_parent": "a6f9db221dff92e9a741fb8b61f44824d7181168",
        "expected_file": "M42FrameChargeExpected",
        "expected_blob": "4586f984364bf8a17de32fb5f08a63d71d2f0f06",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean":
                "3ee9eeada50c3e919a1bddafc37632af603ecb0f",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_projector_excess":
                ("M42FrameChargeExpected.ProjectorExcess",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean"),
        },
    },
    "continuation-m42-spectral-trace": {
        "owner": "M42",
        "expected_file": "M42SpectralTraceExpected",
        "expected_parent": "46e3063f8931354e04540e227074ed683371cc70",
        "expected_freeze": "9bbf52776e75a0f3239545ddf5accd51450b90e4",
        "expected_blob": "db0de237655740ae448d9c99368858f63969de53",
        "expected_provenance": "M42_ARCHIVE_SPECTRAL_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42LowCount.lean":
                "007f87307c6dd0cc9658f0d8aeb655862bc5ed02",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean":
                "de006fd7af0ff0eb9957ee809d05503abb12cc6b",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_low_count80":
                ("Step4PR333Expected.M42SpectralTrace.LowCount",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42LowCount.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_average_symmetric":
                ("Step4PR333Expected.M42SpectralTrace.AverageSymmetric",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_average_energy":
                ("Step4PR333Expected.M42SpectralTrace.AverageEnergy",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_half_from_trace":
                ("Step4PR333Expected.M42SpectralTrace.HalfFromTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_trace_basis":
                ("Step4PR333Expected.M42SpectralTrace.TraceBasis",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_orthonormal_diag_charge":
                ("Step4PR333Expected.M42SpectralTrace.DiagonalCharge",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_spectral_energy":
                ("Step4PR333Expected.M42SpectralTrace.SpectralEnergy",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean"),
        },
    },
    "continuation-m42-m47-trace": {
        "owner": "M42-M47",
        "expected_file": "M42M47TraceTestsExpected",
        "expected_parent": "f43f24449a75bc4f3959c2fd9155047058fe8446",
        "expected_freeze": "9331829da7d70818c095cd0cc51e229e50e0cc99",
        "expected_blob": "3004abd00691430b3aad80f28e194e5c197081e6",
        "expected_provenance": "M42_M47_ARCHIVE_TRACE_STATEMENTS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean":
                "b466098a3976e940af623e932c75800c67ba663f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean":
                "ceafb02d1e0d072a0daad541b46d7185739ac7a9",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_projection_test_le_dim":
                ("M42M47TraceTestsExpected.TestTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_nested_test_charge":
                ("M42M47TraceTestsExpected.NestedCharge",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_centered_test":
                ("M42M47TraceTestsExpected.CenteredTest",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_quotient_test_bound":
                ("M42M47TraceTestsExpected.QuotientTest",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_gain_from_trace":
                ("M42M47TraceTestsExpected.Gain",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_paid_gain102":
                ("M42M47TraceTestsExpected.PaidGain",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean"),
        },
    },
    "continuation-m42-normalized-trace-attributed": {
        "owner": "M42",
        "attributed": True,
        "expected_file": "M42NormalizedTraceExpected",
        "expected_parent": "52b9afe7a17fdc2ba41e20f6212cf029e75bf5d9",
        "expected_freeze": "fc5b73eb72410bbe8bd49e85ecf1c962a8259faa",
        "expected_blob": "1642bdad81434e67a70fd937a84553973baf4940",
        "expected_provenance": "M42_NORMALIZED_FRAME_ARCHIVE_STATEMENT_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean":
                "f82518bb8951431083013d0e8d711731eaf0793e",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24DyadGeometry.lean":
                "d47d87c2fa9939da9add0058929d169e86240fa1",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m42_normalized_trace":
                ("Step4PR333Expected.M42NormalizedTrace.NormalizedTrace",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean"),
        },
    },
    "continuation-m55-finite-class-count": {
        "owner": "M55",
        "expected_file": "M55FiniteClassCountExpected",
        "expected_parent": "9331829da7d70818c095cd0cc51e229e50e0cc99",
        "expected_freeze": "f76885a27074d0e847a2d56477adce7536b69392",
        "expected_blob": "7c89497fd32a3a4aef538d7dc8a074da342b6420",
        "expected_provenance": "M55_ARCHIVE_FINITE_CLASS_CAPS_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteClassCount.lean":
                "12ea86ce08202b3ba7b28fe47b9b46ec1c48caff",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_finite_class_count_bound":
                ("M55FiniteClassCountExpected.ClassCountBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteClassCount.lean"),
        },
    },
    "continuation-m49": {
        "owner": "M49",
        "expected_file": "M49BudgetExpected",
        "expected_freeze": "723712cad79851917e189533971f8fab2984bdb9",
        "expected_parent": "06020dcc018d0ba5d21e43442786f406f9d0ea33",
        "expected_blob": "8efc8adf31bc16ea5be93a0966276419542e35bb",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean": "ffd2e77b6b82e5e786a9cd06aaca3765eff89acf",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_budget_eleven_half":
                ("M49Expected.Budget", "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_scalar_cancel":
                ("M49Expected.Cancel", "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean"),
        },
    },
    "continuation-m51-gamma": {
        "owner": "M51",
        "expected_file": "M51Expected",
        "expected_freeze": "b8abb68d6888d07b1f6354c07936dfb61bb8dc0d",
        "expected_parent": "7dd7ebee52d7a4e0b08a141142128b8b124c354a",
        "expected_blob": "0ece3cceccf1e2dc11273371372399545fb31e7e",
        "source_blobs": {
            "Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean":
                "da7867bc4ea89c0f6a6af6ceb175d396eef7c5ee",
            "Zeta23/Step4Compression/Analytic/GWIN/M51LinearBudgets.lean":
                "1c44c1d937bf3dae5b86e12264e1765378b3fe68",
            "Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean":
                "4f8a9217a1900c793a63a2bfee1f47a790ee6f98",
        },
        "roots": {
            "Zeta23.Step4Compression.Analytic.GWIN.m51_gamma_integral":
                ("M51Expected.GammaIntegral", "Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean"),
            "Zeta23.Step4Compression.Analytic.GWIN.m51_linear_window_of_fixed":
                ("M51Expected.LinearWindow", "Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean"),
        },
    },
    "continuation-m47-frame": {
        "owner": "M47",
        "expected_freeze": "4aa86741c26f3130f30310da1b5bdc5a0987b0f8",
        "expected_parent": "707f966cc80afc6439f3a21ae3a2409780f1b90a",
        "expected_file": "M47FrameRankExpected",
        "expected_blob": "bcf4b46f2b913a79d74ed0aefa1a2d9b38cfa6d6",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean":
                "16f497390237557dcfdd6ef8ea55de3057447f7b",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_family_mass_le":
                ("M47FrameRankExpected.FamilyMass",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_kernel_rank_bound":
                ("M47FrameRankExpected.KernelRank",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_good_image_rank":
                ("M47FrameRankExpected.GoodImageRank",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean"),
        },
    },
    "continuation-m48-tagged": {
        "owner": "M48",
        "expected_freeze": "45c3dedaffd8ffe28f78c6dd156b2bf72e0176fc",
        "expected_parent": "9c3641b9f8f73851d81cff40223b7a4dfe46b560",
        "expected_file": "M48TaggedBasisExpected",
        "expected_blob": "b60c779cc329619f18ecdefd29ebd46872e76649",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean":
                "38847e477dc77d80df7ea1420601dbd6d73b40d3",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean":
                "cecf780988d956d06abe1e602eedee7afe3e63b1",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_span_translates":
                ("M48TaggedBasisExpected.SpanTranslates",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_tagged_basis_exists":
                ("M48TaggedBasisExpected.TaggedBasisExists",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean"),
        },
    },
    "continuation-m50-scalar": {
        "owner": "M50",
        "expected_freeze": "1acd8d2ed4a6adda753204a4c9f6969c016ed817",
        "expected_parent": "516442bb3be1a0c6e6fe0ba7bfe68b10a7a16fc7",
        "expected_file": "M50ScalarExpected",
        "expected_blob": "49b7d2c6c80d83c6c131074a715776dac39af1fa",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean":
                "775546093fb169beac60b4f6735d46317eb15dde",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_choose_epsilon":
                ("M50Expected.ChooseEpsilon",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_coefficient_envelope":
                ("M50Expected.CoefficientEnvelope",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_square_root_tail":
                ("M50Expected.Tail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean"),
        },
    },
    "continuation-m53-m54-core": {
        "owner": "M53-M54",
        "expected_freeze": "0b5c2d7d8c2a3e131041e6d1854e6237f7dc2ffd",
        "expected_parent": "4aa86741c26f3130f30310da1b5bdc5a0987b0f8",
        "expected_file": "M53M54CoreExpected",
        "expected_blob": "39e8e267bb75b9503400ac852cfa3d5703437446",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean":
                "eb60f0902ed86b7dc75c3188ac7897c3c7d6a05b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean":
                "579002bf08bea20a7ba6ce35cf3e9b45e7acb501",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean":
                "4d25f0e943f64e2d0ea77eba74e3a54b24634aaa",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_dual_test_separates":
                ("M53M54CoreExpected.DualTestsSeparate",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_normalized_coefficient":
                ("M53M54CoreExpected.NormalizeCoefficient",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_scale_append":
                ("M53M54CoreExpected.ScaleComplement",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_span_image_top":
                ("M53M54CoreExpected.MapSpanningFamily",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_empty_append":
                ("M53M54CoreExpected.AppendEmpty",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_empty_of_quartic":
                ("M53M54CoreExpected.EmptyFromQuarticBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_self_test_square":
                ("M53M54CoreExpected.SquareBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_end_period_exponent":
                ("M53M54CoreExpected.EndPeriodBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_hook_log_charge":
                ("M53M54CoreExpected.LogHookBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_price_three":
                ("M53M54CoreExpected.ThreefoldPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_price_four":
                ("M53M54CoreExpected.FourfoldPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m53_price_subcubic":
                ("M53M54CoreExpected.SubcubicPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_level_index_cancel":
                ("M53M54CoreExpected.CancelLevelIndex",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_int_bilinear_map":
                ("M53M54CoreExpected.IntegerBilinearTransport",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_hook_bound":
                ("M53M54CoreExpected.IntegerHookPayment",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_paid_self_test":
                ("M53M54CoreExpected.PayDualSelfTest",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m54_clock_price":
                ("M53M54CoreExpected.ClockPayment",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean"),
        },
    },
    "continuation-m55-finite": {
        "owner": "M55",
        "expected_freeze": "b880d39bf67c3499a9ad4da97581995eb10f5f1a",
        "expected_parent": "0b5c2d7d8c2a3e131041e6d1854e6237f7dc2ffd",
        "expected_file": "M55FiniteEvaluationExpected",
        "expected_blob": "b8e2fc5d9ba8f7db7dcf7c7daddf8108f80f1c07",
        "expected_provenance": "M55_MIXED_ARCHIVE_CONTRACTS_AND_RESTATED_SIGNATURES",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean":
                "b949ff3d1c5ef0491359b0c365a04cd04f51d422",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_phase_mul":
                ("M55FiniteEvaluationExpected.PhaseMul",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_phase_norm":
                ("M55FiniteEvaluationExpected.PhaseNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_scaled_phase_bound":
                ("M55FiniteEvaluationExpected.ScaledPhaseBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_finite_arch_bound":
                ("M55FiniteEvaluationExpected.FiniteArchBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_finite_ultra_bound":
                ("M55FiniteEvaluationExpected.FiniteUltraBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_finite_local_bound":
                ("M55FiniteEvaluationExpected.FiniteLocalBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_envelope_phase":
                ("M55FiniteEvaluationExpected.EnvelopePhase",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_unpack_sum":
                ("M55FiniteEvaluationExpected.UnpackSum",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_trace_joint_bounds":
                ("M55FiniteEvaluationExpected.TraceJointBounds",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_order_budget":
                ("M55FiniteEvaluationExpected.OrderBudget",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_paid_arch_count":
                ("M55FiniteEvaluationExpected.PaidArchCount",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_logarithmic_price":
                ("M55FiniteEvaluationExpected.LogarithmicPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean"),
        },
    },
    "continuation-st27-retained": {
        "owner": "ST27",
        "expected_freeze": "4ef26df81d5176bd32c271336e2eac3365d15d8f",
        "expected_parent": "b880d39bf67c3499a9ad4da97581995eb10f5f1a",
        "expected_file": "ST27RetainedScaleExpected",
        "expected_blob": "486c8ab2c121f6cff328708b862cfa1784ac4f73",
        "source_blobs": {
            "Zeta23/Step4Compression/Analytic/GWIN/ST27RetainedScale.lean":
                "68702db1fd45ffcd90c5b468f7ae39f4d46aa898",
        },
        "roots": {
            "Zeta23.Step4Compression.Analytic.GWIN.retained_scale_remainder_bound":
                ("ST27RetainedScaleExpected.ChangeOfScale",
                 "Zeta23/Step4Compression/Analytic/GWIN/ST27RetainedScale.lean"),
            "Zeta23.Step4Compression.Analytic.GWIN.retained_scale_signed_correction_bound":
                ("ST27RetainedScaleExpected.SecondScale",
                 "Zeta23/Step4Compression/Analytic/GWIN/ST27RetainedScale.lean"),
            "Zeta23.Step4Compression.Analytic.GWIN.retained_scale_one_sided_upper":
                ("ST27RetainedScaleExpected.OriginalScale",
                 "Zeta23/Step4Compression/Analytic/GWIN/ST27RetainedScale.lean"),
        },
    },
    "continuation-st2-st3-sawtooth": {
        "owner": "ST2-ST3",
        "expected_freeze": "d50b0c6801b52090b06b3f45df6261487cdfdbf0",
        "expected_parent": "d9d4cb1492e840078894983c50c317f5f6e32dc7",
        "expected_file": "StrategicSawtoothExpected",
        "expected_blob": "cf3ae872f015df80713fd574b39670760d4c8e78",
        "source_blobs": {
            "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtooth.lean":
                "db68eeffb6539a138d68ded6811391e6d6914e8f",
        },
        "roots": {
            "Zeta23.Step4Compression.Native.DirectSampling.factorial_sawtooth":
                ("StrategicSawtoothExpected.FactorialSawtooth",
                 "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtooth.lean"),
            "Zeta23.Step4Compression.Native.DirectSampling.high_tail_sawtooth":
                ("StrategicSawtoothExpected.HighTailSawtooth",
                 "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtooth.lean"),
        },
    },
    "continuation-st2-st3-floor": {
        "owner": "ST2-ST3-CONTINUUM",
        "expected_freeze": "989f29a8b5ff518472043936a11bcad345eca63d",
        "expected_parent": "e502e02c6a16cf1f0abfcf77b7e52ce19b4da0d7",
        "expected_file": "StrategicSawtoothContinuumExpected",
        "expected_blob": "40225d7008f69c8c2c840b23d5e28cbbc323358b",
        "source_blobs": {
            "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtoothContinuum.lean":
                "b7c94e6cf6ca22f3cfcb91d19dffde372554ec5b",
        },
        "roots": {
            "Zeta23.Step4Compression.Native.DirectSampling.integral_floor_div_eq_cofactor":
                ("StrategicSawtoothContinuumExpected.FloorIntegral",
                 "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtoothContinuum.lean"),
            "Zeta23.Step4Compression.Native.DirectSampling.integral_floor_div_eq_harmonic":
                ("StrategicSawtoothContinuumExpected.HarmonicIntegral",
                 "Zeta23/Step4Compression/Native/DirectSampling/StrategicSawtoothContinuum.lean"),
        },
    },
    "continuation-m30-metric": {
        "owner": "M30",
        "expected_freeze": "6ebb7eba2cd7ab8805fade216355af071ade5971",
        "expected_parent": "b0dccf44d26c7262a3c76f8603ff7612a0d7cf71",
        "expected_file": "M30MetricBandExpected",
        "expected_blob": "8284093ebe99158c18879ab50cc9361d205735d5",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M30MetricBandScalar.lean":
                "bf342c6f1098e1dc98caeb2a0cf48416eb63b50f",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m30_band_test_margin":
                ("Step4PR333Expected.M30MetricBand.TestMargin",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M30MetricBandScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m30_band_large_mass":
                ("Step4PR333Expected.M30MetricBand.LargeMass",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M30MetricBandScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m30_band_rank_tail":
                ("Step4PR333Expected.M30MetricBand.RankTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M30MetricBandScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m30_band_angle_tail":
                ("Step4PR333Expected.M30MetricBand.AngleTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M30MetricBandScalar.lean"),
        },
    },
    "continuation-m31-occupation": {
        "owner": "M31",
        "expected_freeze": "8593316ea88233ec938c6869df977d4cbab6e858",
        "expected_parent": "9f1175933a5ca7a1cead270ae7c5a5471c86fe0c",
        "expected_file": "M31OccupationExpected",
        "expected_blob": "59fbe7398770b07c2f453efe6e523f3514c54172",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean":
                "05950437c1590a1479d28762b42057e038839789",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_occupation_rank_price":
                ("Step4PR333Expected.M31Occupation.RankPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_occupation_square_cap":
                ("Step4PR333Expected.M31Occupation.SquareCap",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_narrow_band_rank_obstruction":
                ("Step4PR333Expected.M31Occupation.RankObstruction",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_separated_band_cost_obstruction":
                ("Step4PR333Expected.M31Occupation.CostObstruction",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_two_band_angle_identity":
                ("Step4PR333Expected.M31Occupation.AngleIdentity",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m31_low_band_tail":
                ("Step4PR333Expected.M31Occupation.NecessaryLowTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean"),
        },
    },
    "continuation-m32-vacuum": {
        "owner": "M32",
        "expected_freeze": "4132efaeba419fa1e5a3b08845323fbcf654cde4",
        "expected_parent": "70b721ec22f8862a53ed3ed2da6dba1afe7e1387",
        "expected_file": "M32VacuumExpected",
        "expected_blob": "49d6a33692d6eb42fec71ce9b98f0ecdcd29a97e",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32OrderedProduct.lean":
                "0ecf65fc93817c31203c8f33d68bfa139c3929d9",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean":
                "cd1d08521807102132a903098704b440bbb93869",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_complement_product":
                ("Step4PR333Expected.M32Vacuum.ComplementProduct",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_inverse_product_tail":
                ("Step4PR333Expected.M32Vacuum.InverseProductTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_global_vacuum_price":
                ("Step4PR333Expected.M32Vacuum.GlobalVacuumPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_one_sub_power":
                ("Step4PR333Expected.M32Vacuum.OneSubPower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_chain_condition_ratio":
                ("Step4PR333Expected.M32Vacuum.ChainConditionRatio",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_near_identity_norm":
                ("Step4PR333Expected.M32Vacuum.NearIdentityNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m32_ordered_product_norm":
                ("Step4PR333Expected.M32Vacuum.OrderedProductNorm",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M32VacuumScalar.lean"),
        },
    },
    "continuation-m47-coordinates": {
        "owner": "M47-COORDINATES",
        "expected_freeze": "a687c8ae49c3697399a16acd75d202d75c42fc4b",
        "expected_parent": "c4678b80761edccfa850de308d4ef6ac9d2a2338",
        "expected_file": "M47CoordinatesExpected",
        "expected_blob": "450fa49d8aaadcc33d14d4e13bdaed056659b5e3",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean":
                "f30f4af0efd1924dea0a528fa0b0afc4e0bbf689",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_coord_inner":
                ("M47CoordinatesExpected.Inner",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_matrix_action":
                ("M47CoordinatesExpected.Action",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_matrix_projection":
                ("M47CoordinatesExpected.Projection",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean"),
        },
    },
    "continuation-m33-m35-core": {
        "owner": "M33-M35",
        "expected_freeze": "2349bb77987b1d96e3915e9340ee43d7ec4be867",
        "expected_parent": "a687c8ae49c3697399a16acd75d202d75c42fc4b",
        "expected_file": "M33M35CoreExpected",
        "expected_blob": "98a6161b589e04e056a6ada6687d7387b2ef2912",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean":
                "0d74e1ac17379655b3f6e0f69c175ed61d671127",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ResidueCount.lean":
                "1ebb5a4af96be81b47d2ad784b4fe36078c03afb",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean":
                "427a52a1b29db1b2ec474b7f272c56f144cae8cd",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_weighted_pairing_tail":
                ("M33M35CoreExpected.WeightedPairingTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_pairing_to_vector_bound":
                ("M33M35CoreExpected.PairingToVectorBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_normalized_factor":
                ("M33M35CoreExpected.NormalizeFactor",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_residue_hyperplanes_le":
                ("M33M35CoreExpected.ResidueHyperplaneCount",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ResidueCount.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_residue_lines_le":
                ("M33M35CoreExpected.ResidueLineCount",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ResidueCount.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_cross_price":
                ("M33M35CoreExpected.CrossPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_projection_pairing":
                ("M33M35CoreExpected.ProjectionPairing",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_projection_dual_upper":
                ("M33M35CoreExpected.ProjectionDualUpper",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_projection_dual_lower":
                ("M33M35CoreExpected.ProjectionDualLower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_energy_transfer":
                ("M33M35CoreExpected.EnergyTransfer",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean"),
        },
    },
    "continuation-m33-m34-words": {
        "owner": "M33-M34",
        "expected_freeze": "d647a518c7ce5916eb8f240c7852f774780fd3d3",
        "expected_parent": "ba3d70c19498db744ddfacc96d99cc3e4c91a2bb",
        "expected_file": "M33M34WalkWordsExpected",
        "expected_blob": "0ff07a77fee5a97e15296c7a9296bce848c45b76",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean":
                "eb4b669362c6a80664af51876201e2628d925f83",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean":
                "6bd0eab4e0c76a9f5762c440d5c5ff810b71ccbb",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean":
                "b088ff694591f25ff65444d969de5176f943d1da",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_coarse_step_weight":
                ("M33M34WalkWordsExpected.CoarseStepWeight",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_finite_path_receipt":
                ("M33M34WalkWordsExpected.FinitePathReceipt",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_geometric_partial":
                ("M33M34WalkWordsExpected.GeometricPartial",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_geometric_price":
                ("M33M34WalkWordsExpected.GeometricPrice",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_hasSum_of_finite_bound":
                ("M33M34WalkWordsExpected.HasSumOfFiniteBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_large_rank_power":
                ("M33M34WalkWordsExpected.LargeRankPower",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_pow_two_dominates":
                ("M33M34WalkWordsExpected.PowTwoDominates",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_rational_tail_finite":
                ("M33M34WalkWordsExpected.RationalTail",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_selected_path_mass_le":
                ("M33M34WalkWordsExpected.SelectedPathMass",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_walk_mass_bound":
                ("M33M34WalkWordsExpected.WalkMassBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_walk_mass_eq_path_sum":
                ("M33M34WalkWordsExpected.WalkMassPathSum",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m33_walk_tail_bound":
                ("M33M34WalkWordsExpected.WalkTailBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_finite_word_bound":
                ("M33M34WalkWordsExpected.FiniteWordBound",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_mem_words":
                ("M33M34WalkWordsExpected.MemWords",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_normalize_word":
                ("M33M34WalkWordsExpected.NormalizeWord",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_word_mass":
                ("M33M34WalkWordsExpected.WordMass",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m34_word_price_nonneg":
                ("M33M34WalkWordsExpected.WordPriceNonneg",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean"),
        },
    },
    "continuation-m35-invariant": {
        "owner": "M35-INVARIANT",
        "expected_freeze": "4fd7a97de9f9959833ce8e0871537e6a8338b13c",
        "expected_parent": "ef68387f92ddea353bd6220a8d35a89a79cc0a90",
        "expected_file": "M35InvariantExpected",
        "expected_blob": "a1f47deca97fae463a16362aa2c92f9f30cbe99d",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean":
                "9d61a068fd1b366bab16c5019a24e6251df434bf",
        },
        "roots": {
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_minimal_invariant":
                ("M35InvariantExpected.MinimalInvariant",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_invariant_orthogonal":
                ("M35InvariantExpected.InvariantOrthogonal",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_orthogonal_residual":
                ("M35InvariantExpected.OrthogonalResidual",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_residual_rank_drop":
                ("M35InvariantExpected.ResidualRankDrop",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_split_invariant":
                ("M35InvariantExpected.SplitInvariant",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m35_eigenspace_invariant":
                ("M35InvariantExpected.EigenspaceInvariant",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean"),
        },
    },
}
RESEARCH_SOURCE_SCOPES = {
    source: scope for scope, intake in RESEARCH_INTAKES.items() for source in intake["source_blobs"]
}
RESEARCH_SHARED_SOURCES = {
    "continuation-m51-m50-handoff-attributed": ('Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean',
     'Zeta23/Step4Compression/Analytic/GWIN/M51LinearBudgets.lean',
     'Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean',
     'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean'),
    "continuation-m43-actual-isotypic-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrowDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSourceDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualChain.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWordDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLettersDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationPrice.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWordDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssemblyDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualMetric.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualOrbit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualOrbitDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiver.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverage.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalBlocks.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergy.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergyDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42LowCount.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42M35Bridge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralHalf.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CoordinateDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Grouping.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Intertwiners.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43OrbitMatrixCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean",
    ),
    "continuation-m35-actual-orbit-average-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergyDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
    ),
    "continuation-m35-physical-blocks-receiver-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PhysicalEnergyDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ActualOrbitDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35IsotypicReceiverCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35BlockTrace.lean",
    ),
    "continuation-m43-orbit-matrix": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CoordinateDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43Coordinates.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean",
    ),
    'continuation-m35-actual-physical-attributed': ('Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrowDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSourceDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualChain.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34ActualTail.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWord.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34GlobalWordDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLettersDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCoreDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationPrice.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWordDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssemblyDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCore.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35MetricCoreDefs.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35PeterssonReceipt.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M35ProjectionEnergy.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitCore.lean',
                                                 'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean'),
    "continuation-m34-actual-archive-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrowDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualChain.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSourceDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLettersDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SaturationCoreDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWord.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34SmithWordDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssembly.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordAssemblyDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean",
    ),
    'continuation-m49-attributed-handoff-source': ('Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean'),
    'continuation-m50-attributed-handoff-source': ('Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48AttributedShort.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49AttributedHandoff.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49ExactLong.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedHandoff.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50Population.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRatesData.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean',
     'Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean'),
    "continuation-m47-physical-covariance-attributed": ("Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean",),
    "continuation-m28-paid-source-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M28SpectralScalar.lean",
    ),
    "continuation-m49-remaining-receivers-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean",
    ),
    "continuation-m48-retained-short-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
    ),
    "continuation-m48-attributed-short-source": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ActualPrefix.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
    ),
    "continuation-m48-fixed-prefix-bridge": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
    ),
    "continuation-m34-word-assembly": ("Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean",),
    "continuation-st28-actual-height-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/ST28HeightRoot.lean",
    ),
    "continuation-m33-actual-chain-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33PairingTail.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrdered.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSourceDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33VacuumSource.lean",
    ),
    "continuation-m51-polar-attributed": (
        "Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearBudgets.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean",
    ),
    "continuation-m43-basis-evaluation": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43CommonBasisCore.lean",
    ),
    "continuation-m43-common-basis": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean",
    ),
    "continuation-m43-finite-coordinates": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenGroupingDefs.lean",
    ),
    "continuation-m43-eigencopy-grouping": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean",
    ),
    "continuation-m50-population-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49QuotientReceipt.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorAdapters.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRatesData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean",
    ),
    "continuation-m50-tagged-selector-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean",
    ),
    "continuation-m34-smith-word-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLettersDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34LocalLetters.lean",
    ),
    "continuation-m34-local-letters-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33M34WalkWordsDefs.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33WalkMajorant.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M34WordCode.lean",
    ),
    "continuation-m35-metric-core-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M33TriangleOrderedDefs.lean",
    ),
    "continuation-m42-actual-trace-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
    ),
    "continuation-m42-m35-petersson-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42LowCount.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralHalf.lean",
    ),
    "continuation-m42-m47-actual-frame-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean",
    ),
    "continuation-m42-m47-direct-s3-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42LowCount.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42SpectralTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47HilbertCoordinates.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean",
    ),
    "continuation-m48-actual-prefix": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceMean.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47FrameRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M47TraceRank.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
    ),
    "continuation-m48-m49-tagged-handoff": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
    ),
    "continuation-m53-actual-completion": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean",
    ),
    "continuation-m53-tagged-handoff": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53ActualPeriodComplement.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53EmptyCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean",
    ),
    "continuation-m54-actual-scales": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean",
    ),
    "continuation-m54-sharp-handoff": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53EmptyCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualPeriodSelfTest.lean",
    ),
    "continuation-m54-sharp-period": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PeriodCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M53PriceCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54ActualScales.lean",
    ),
    "continuation-m55-end-period-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean",
    ),
    "continuation-m55-full-actual-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55EndPeriodSet.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M55FiniteEvaluationCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M54DualPriceCore.lean",
    ),
    "continuation-m42-spectral-trace": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
    ),
    "continuation-m42-normalized-trace-attributed": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42TraceTests.lean",
    ),
    "continuation-m47-frame": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FrameCharge.lean",
    ),
}
ROOT_COUNTS = {
    ("compact", "continuation-m51-m50-handoff-attributed"): 3,
    ("compact", "continuation-m43-actual-isotypic-attributed"): 4,
    ("compact", "continuation-m35-actual-orbit-average-attributed"): 4,
    ("compact", "continuation-m35-physical-blocks-receiver-attributed"): 1,
    ("compact", "continuation-m43-orbit-matrix"): 3,
    ('compact', 'continuation-m35-actual-physical-attributed'): 5,
    ("compact", "continuation-m34-actual-archive-attributed"): 10,
    ("compact", "continuation-m49-attributed-handoff-source"): 6,
    ("compact", "continuation-m50-attributed-handoff-source"): 2,
    ("compact", "continuation-m47-physical-covariance-attributed"): 12,
    ("generic", "continuation-m28-scalar"): 4,
    ("compact", "continuation-m28-paid-source-attributed"): 5,
    ("compact", "continuation-m49-remaining-receivers-attributed"): 4,
    ("compact", "continuation-m48-retained-short-attributed"): 3,
    ("compact", "continuation-m48-attributed-short-source"): 3,
    ("compact", "continuation-m48-fixed-prefix-bridge"): 2,
    ("generic", "continuation-m34-word-assembly"): 7,
    ("generic", "continuation-m35-finite-orbit-average"): 5,
    ("compact", "continuation-m34-saturation-core"): 4,
    ("compact", "continuation-st28-actual-height-attributed"): 2,
    ("compact", "continuation-m33-vacuum-source-attributed"): 7,
    ("compact", "continuation-m33-actual-chain-attributed"): 7,
    ("compact", "continuation-m51-polar-attributed"): 3,
    ("compact", GWIN02_SCOPE): 1,
    ("generic", SLACK_SCOPE): 1,
    ("compact", "continuation-m35-block-trace"): 9,
    ("compact", "continuation-m43-basis-evaluation"): 1,
    ("compact", "continuation-m43-common-basis"): 4,
    ("compact", "continuation-m43-finite-coordinates"): 17,
    ("compact", "continuation-m43-eigencopy-grouping"): 7,
    ("compact", "continuation-m50-population-attributed"): 5,
    ("compact", "continuation-m50-tagged-selector-attributed"): 15,
    ("compact", "continuation-m50-wide-rebase-attributed"): 5,
    ("compact", "continuation-m34-smith-word-attributed"): 8,
    ("compact", "continuation-m33-ordered-triangle-attributed"): 3,
    ("compact", "continuation-m34-local-letters-attributed"): 7,
    ("compact", "continuation-m35-metric-core-attributed"): 7,
    ("compact", "continuation-m42-actual-trace-attributed"): 3,
    ("compact", "continuation-m42-m35-petersson-attributed"): 1,
    ("compact", "continuation-m42-m47-actual-frame-attributed"): 6,
    ("compact", "continuation-m42-m47-direct-s3-attributed"): 13,
    ("compact", "continuation-m48-actual-prefix"): 1,
    ("compact", "continuation-m48-m49-tagged-handoff"): 14,
    ("compact", "continuation-m49-fixed-height"): 16,
    ("compact", "continuation-m53-actual-completion"): 3,
    ("compact", "continuation-m53-tagged-handoff"): 4,
    ("compact", "continuation-m54-actual-scales"): 4,
    ("compact", "continuation-m54-sharp-handoff"): 5,
    ("compact", "continuation-m54-sharp-period"): 1,
    ("compact", "continuation-m55-end-period-attributed"): 2,
    ("compact", "continuation-m55-full-actual-attributed"): 17,
    ("generic", "continuation-rh2-continuum-center"): 1,
    ("generic", "continuation-rh2-rational-centering"): 3,
    ("generic", "continuation-st28-height-root"): 1,
    ("generic", "continuation-st31-weyl-denominator"): 2,
    ("compact", "continuation-m42-spectral-trace"): 7,
    ("generic", "continuation-m42-frame"): 1,
    ("generic", "continuation-m42-m47-trace"): 6,
    ("generic", "continuation-m55-finite-class-count"): 1,
    ("compact", "continuation-m42-normalized-trace-attributed"): 1,
    ("generic", "continuation-m49"): 2,
    ("generic", "continuation-m51-gamma"): 2,
    ("generic", "continuation-m47-frame"): 3,
    ("generic", "continuation-m48-tagged"): 2,
    ("generic", "continuation-m50-scalar"): 3,
    ("generic", "continuation-m53-m54-core"): 17,
    ("generic", "continuation-m55-finite"): 12,
    ("generic", "continuation-st27-retained"): 3,
    ("native", "continuation-st2-st3-sawtooth"): 2,
    ("native", "continuation-st2-st3-floor"): 2,
    ("generic", "continuation-m30-metric"): 4,
    ("generic", "continuation-m31-occupation"): 6,
    ("generic", "continuation-m32-vacuum"): 7,
    ("generic", "continuation-m47-coordinates"): 3,
    ("generic", "continuation-m33-m35-core"): 10,
    ("generic", "continuation-m33-m34-words"): 17,
    ("generic", "continuation-m35-invariant"): 6,
    ("generic", "original"): 42,
    ("native", "original"): 70,
    ("native", "source-joins"): 2,
    ("compact", "original"): 56,
    ("calibration", "original"): 1,
    ("generic", "continuation"): 11,
    ("compact", "continuation"): 12,
    ("compact", "continuation-attributed"): 2,
    ("compact", "continuation-intake-core"): 46,
    ("compact", "continuation-intake-attributed"): 10,
    ("compact", "continuation-intake-population"): 3,
}
DEFINITION_COUNTS = {("native", "original"): 5, ("compact", "original"): 22}


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO), *args])


def revision(ref):
    return git("rev-parse", ref).decode().strip()


def frozen_json(commit, name):
    return json.loads(git("show", f"{commit}:{PREFIX}{name}"))


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def expected_repo_path(name):
    return f"{PREFIX}expected/{name}.lean"


def expected_stage_path(name):
    return f"Step4PR333Expected/{name}.lean"


def expected_name(root):
    if "expected_file" in root:
        return root["expected_file"]
    return root["expected"].split(".")[1] + "Expected"


def authenticate_expected_sources(initial, head, successor_freeze):
    sources = initial.copy()
    for historical_head, filename in (
        (M37_HEAD, "M37_REPAIRS.json"),
        (M39_HEAD, "M39_REPAIRS.json"),
    ):
        repairs = frozen_json(historical_head, filename)["expected_repairs"]
        require(len(repairs) == 4, f"historical expected-source count at {historical_head}")
        for name, repair in repairs.items():
            path = expected_repo_path(name)
            require(sources[name] == repair["old_freeze"], f"expected source chain for {name}")
            require(revision(f"{sources[name]}:{path}") == repair["old_blob"], f"old blob for {name}")
            freeze = repair["new_freeze"]
            require(revision(f"{freeze}:{path}") == repair["new_blob"], f"new blob for {name}")
            require(revision(f"{historical_head}:{path}") == repair["new_blob"], f"historical head blob for {name}")
            sources[name] = freeze

    require(successor_freeze == SLOW_ORDER_FREEZE, f"set {EXPECTED_FREEZE_ENV} to the exact freeze commit")
    require(revision(f"{successor_freeze}^{{commit}}") == successor_freeze, "expected-source freeze must be a commit")
    require(git("rev-list", "--parents", "-n", "1", successor_freeze).decode().split() ==
            [successor_freeze, M39_HEAD], "expected-source freeze must directly succeed M39")
    require(git("merge-base", successor_freeze, head).decode().strip() == successor_freeze, "freeze must be in successor ancestry")
    path = expected_repo_path(SLOW_ORDER_EXPECTED)
    require(git("diff", "--name-status", "--no-renames", M39_HEAD, successor_freeze).decode().splitlines() ==
            [f"M\t{path}"], "unexpected changes in SlowOrderExpected freeze")
    require(revision(f"{sources[SLOW_ORDER_EXPECTED]}:{path}") == revision(f"{M39_HEAD}:{path}"), "historical SlowOrderExpected blob")
    require(revision(f"{successor_freeze}:{path}") == SLOW_ORDER_BLOB, "SlowOrderExpected freeze blob")
    check_lexical(git("show", f"{M39_HEAD}:{path}").decode("utf-8"),
                  git("show", f"{successor_freeze}:{path}").decode("utf-8"))
    sources[SLOW_ORDER_EXPECTED] = successor_freeze

    parent, freeze = SAMPLING_EXPECTED_PARENT, SAMPLING_EXPECTED_FREEZE
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() ==
            [freeze, parent], "sampling expected-source freeze parent differs")
    require(git("merge-base", freeze, head).decode().strip() == freeze,
            "sampling expected-source freeze must be in successor ancestry")
    changes = [f"M\t{expected_repo_path(name)}" for name in sorted(SAMPLING_EXPECTED_REPAIRS)]
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            changes, "unexpected changes in sampling expected-source freeze")
    for name, (old_blob, new_blob) in SAMPLING_EXPECTED_REPAIRS.items():
        path = expected_repo_path(name)
        require(revision(f"{sources[name]}:{path}") == revision(f"{parent}:{path}") == old_blob,
                f"historical {name} blob differs")
        require(revision(f"{freeze}:{path}") == new_blob, f"{name} freeze blob differs")
        before = git("show", f"{parent}:{path}").decode("utf-8")
        after = git("show", f"{freeze}:{path}").decode("utf-8")
        check_lexical(before, after)
        require(re.sub(r"\bexp\(", "exp (", before) == after, f"{name} parser correction differs")
        sources[name] = freeze

    parent, freeze = WEIGHTED_EXPECTED_PARENT, WEIGHTED_EXPECTED_FREEZE
    path = expected_repo_path(WEIGHTED_EXPECTED)
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() ==
            [freeze, parent], "weighted expected-source freeze parent differs")
    require(git("merge-base", freeze, head).decode().strip() == freeze,
            "weighted expected-source freeze is not in successor ancestry")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "weighted expected-source freeze must change only its fixture")
    require(revision(f"{sources[WEIGHTED_EXPECTED]}:{path}") == revision(f"{parent}:{path}") ==
            WEIGHTED_EXPECTED_OLD_BLOB, "historical weighted expected-source blob differs")
    require(revision(f"{freeze}:{path}") == WEIGHTED_EXPECTED_BLOB, "weighted expected-source freeze blob differs")
    before = git("show", f"{parent}:{path}").decode("utf-8")
    after = git("show", f"{freeze}:{path}").decode("utf-8")
    require(before.count("ρ ∈ zetaZeroConfig.carrier") == 1
            and before.replace("ρ ∈ zetaZeroConfig.carrier", "ρ ∈ Zeta23.zetaZeroConfig.carrier") == after,
            "weighted expected-source freeze must qualify only the zero carrier")
    sources[WEIGHTED_EXPECTED] = freeze

    parent, freeze = M24_M25_EXPECTED_PARENT, M24_M25_EXPECTED_FREEZE
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() == [freeze, parent],
            "M24/M25 expected-source freeze parent differs")
    require(git("merge-base", freeze, head).decode().strip() == freeze,
            "M24/M25 expected-source freeze must be in successor ancestry")
    changes = [f"M\t{expected_repo_path(name)}" for name in sorted(M24_M25_EXPECTED_REPAIRS)]
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() == changes,
            "unexpected changes in M24/M25 expected-source freeze")
    for name, (old_blob, new_blob) in M24_M25_EXPECTED_REPAIRS.items():
        path = expected_repo_path(name)
        require(sources[name] == M24_M25_EXPECTED_HISTORICAL, f"historical {name} registration differs")
        require(revision(f"{sources[name]}:{path}") == revision(f"{parent}:{path}") == old_blob,
                f"historical {name} blob differs")
        require(revision(f"{freeze}:{path}") == new_blob, f"{name} freeze blob differs")
        before, after = (git("show", f"{node}:{path}") for node in (parent, freeze))
        if name == "ContinuationM24FillingExpected":
            require(before.count(b"{E : Type u}") == 1 and before.replace(b"{E : Type u}", b"{E : Type}") == after,
                    "M24 Filling fixture must match the retained universe-0 interface")
        else:
            check_lexical(before.decode("utf-8"), after.decode("utf-8"))
            require(before.count(b"exp(") == 2 and before.replace(b"exp(", b"exp (") == after,
                    "M25 fixture must only add the two required application spaces")
        sources[name] = freeze

    # Retain the previous two-file fixture freeze verbatim, then authenticate
    # the later whitespace-only M25 successor as a separate single-file commit.
    name = "ContinuationM25Expected"
    path = expected_repo_path(name)
    parent = "2b68a1d293daac1a78f85211243f8ba39b7e92c9"
    freeze = "58427788538ccc0b74c794549a5cc29bbfc8cef6"
    old_blob = "9da1448895d9089cb6deee9f24c4a415fa0950ec"
    new_blob = "bfab1ce233972c71cf865d9bc7bb4f881c89eacb"
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() ==
            [freeze, parent], "M25 parser successor parent differs")
    require(git("merge-base", sources[name], parent).decode().strip() == sources[name]
            and git("merge-base", freeze, head).decode().strip() == freeze,
            "M25 parser successor ancestry differs")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "M25 parser successor changed more than its fixture")
    require(revision(f"{sources[name]}:{path}") == revision(f"{parent}:{path}") == old_blob
            and revision(f"{freeze}:{path}") == new_blob, "M25 parser successor blob differs")
    before, after = (git("show", f"{node}:{path}").decode("utf-8") for node in (parent, freeze))
    check_lexical(before, after)
    old = "0≤m → 0≤t → m≤2*exp (X/2) → t≤15*exp (5*X) → 1000≤exp ell"
    new = "0 ≤ m → 0 ≤ t → m ≤ 2*exp (X/2) → t ≤ 15*exp (5*X) → 1000 ≤ exp ell"
    require(before.count(old) == 1 and before.replace(old, new) == after,
            "M25 parser successor must only separate the five comparison tokens")
    sources[name] = freeze

    parent, freeze = M26_EXPECTED_PARENT, M26_EXPECTED_FREEZE
    path = expected_repo_path(M26_EXPECTED)
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() == [freeze, parent],
            "M26 expected-source freeze parent differs")
    require(git("merge-base", freeze, head).decode().strip() == freeze,
            "M26 expected-source freeze is not in successor ancestry")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "M26 expected-source freeze must change only its fixture")
    require(sources[M26_EXPECTED] == M24_M25_EXPECTED_HISTORICAL and
            revision(f"{sources[M26_EXPECTED]}:{path}") == revision(f"{parent}:{path}") ==
            M26_EXPECTED_OLD_BLOB, "historical M26 expected-source blob differs")
    require(revision(f"{freeze}:{path}") == M26_EXPECTED_BLOB, "M26 expected-source freeze blob differs")
    before, after = (git("show", f"{node}:{path}") for node in (parent, freeze))
    prefix = re.match(rb"(/-!.*?-/\n)((?:import [^\n]+\n)+)\n", before, re.S)
    require(prefix is not None and prefix[2] + b"\n" + prefix[1] + b"\n" + before[prefix.end():] == after,
            "M26 fixture must only move its module documentation below the existing imports")
    sources[M26_EXPECTED] = freeze

    parent, freeze = M21_PRESPREAD_EXPECTED_PARENT, M21_PRESPREAD_EXPECTED_FREEZE
    path = expected_repo_path(M21_PRESPREAD_EXPECTED)
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() == [freeze, parent],
            "M21 pre-spread expected-source freeze parent differs")
    require(git("merge-base", M21_PRESPREAD_EXPECTED_HISTORICAL, parent).decode().strip() ==
            M21_PRESPREAD_EXPECTED_HISTORICAL
            and git("merge-base", freeze, head).decode().strip() == freeze,
            "M21 pre-spread expected-source freeze differs in ancestry")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "M21 pre-spread expected-source freeze must change only its fixture")
    require(sources[M21_PRESPREAD_EXPECTED] == M21_PRESPREAD_EXPECTED_HISTORICAL
            and revision(f"{sources[M21_PRESPREAD_EXPECTED]}:{path}") == revision(f"{parent}:{path}") ==
            M21_PRESPREAD_EXPECTED_OLD_BLOB, "historical M21 pre-spread expected source differs")
    require(revision(f"{freeze}:{path}") == M21_PRESPREAD_EXPECTED_BLOB,
            "M21 pre-spread expected-source freeze blob differs")
    before, after = (git("show", f"{node}:{path}") for node in (parent, freeze))
    # Filling has a universe-zero field parameter. The ambient inner-product space remains polymorphic.
    require(before.count(b"{E : Type u}") == 4
            and before.replace(b"{E : Type u}", b"{E : Type}") == after,
            "M21 pre-spread expected-source freeze must only correct four retained Filling binders")
    sources[M21_PRESPREAD_EXPECTED] = freeze

    parent, freeze = M15_COVERAGE_EXPECTED_PARENT, M15_COVERAGE_EXPECTED_FREEZE
    path = expected_repo_path(M15_COVERAGE_EXPECTED)
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() == [freeze, parent],
            "M15 coverage expected-source freeze parent differs")
    require(git("merge-base", M15_COVERAGE_EXPECTED_HISTORICAL, parent).decode().strip() ==
            M15_COVERAGE_EXPECTED_HISTORICAL
            and git("merge-base", freeze, head).decode().strip() == freeze,
            "M15 coverage expected-source freeze differs in ancestry")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "M15 coverage expected-source freeze must change only its fixture")
    require(sources[M15_COVERAGE_EXPECTED] == M15_COVERAGE_EXPECTED_HISTORICAL
            and revision(f"{sources[M15_COVERAGE_EXPECTED]}:{path}") == revision(f"{parent}:{path}") ==
            M15_COVERAGE_EXPECTED_OLD_BLOB, "historical M15 coverage expected source differs")
    require(revision(f"{freeze}:{path}") == M15_COVERAGE_EXPECTED_BLOB,
            "M15 coverage expected-source freeze blob differs")
    before, after = (git("show", f"{node}:{path}") for node in (parent, freeze))
    scope_line = b"open scoped Matrix ComplexOrder BigOperators\n"
    require(before.count(scope_line) == 1
            and before.replace(scope_line, b"open scoped Matrix ComplexOrder BigOperators Fint\n") == after,
            "M15 coverage expected-source freeze must only activate Fint")
    sources[M15_COVERAGE_EXPECTED] = freeze

    parent, freeze = REBASE_EXPECTED_PARENT, REBASE_EXPECTED_FREEZE
    path = expected_repo_path(REBASE_EXPECTED)
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() == [freeze, parent]
            and git("merge-base", freeze, head).decode().strip() == freeze,
            "rebase expected-source freeze differs in ancestry")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"M\t{path}"], "rebase expected-source freeze must change only its fixture")
    require(revision(f"{sources[REBASE_EXPECTED]}:{path}") == revision(f"{parent}:{path}") ==
            REBASE_EXPECTED_OLD_BLOB and revision(f"{freeze}:{path}") == REBASE_EXPECTED_BLOB,
            "rebase expected-source blob differs")
    before, after = (git("show", f"{node}:{path}") for node in (parent, freeze))
    previous_open = b"open Real Set Filter Parameters\n"
    require(before.count(previous_open) == 1
            and before.replace(previous_open, previous_open + b"open scoped Finset\n") == after,
            "rebase fixture must only activate Finset notation")
    sources[REBASE_EXPECTED] = freeze

    for name, freeze in sources.items():
        path = expected_repo_path(name)
        require(revision(f"{head}:{path}") == revision(f"{freeze}:{path}"), f"unexpected expected-source blob for {name}")
    return sources


def matches_reviewed_fixture_notation(owner, fixture, original, repaired):
    """Match the exact notation edit reviewed for this owner and fixture."""
    edit = {
        ("M34-ACTUAL-ARCHIVE", "M34ActualArchiveExpected"): (
            "(hm : 1≤m)".encode(), "(hm : 1 ≤ m)".encode(),
        ),
        ("M33-ORDERED-TRIANGLE", "M33OrderedTriangleExpected"): (
            b"open ComplexInnerProductSpace Finset Module ComplexConjugate\n",
            b"open ComplexInnerProductSpace Finset Module ComplexConjugate\nopen scoped InnerProductSpace\n",
        ),
        ("M35-ACTUAL-ORBIT-AVERAGE", "M35ActualOrbitAverageExpected"): (
            b"open scoped InnerProductSpace BigOperators\n",
            b"open scoped InnerProductSpace BigOperators\nopen scoped Fint\n",
        ),
        ("M49-FIXED-HEIGHT", "M49FixedHeightExpected"): (
            b"open scoped Matrix ComplexOrder BigOperators\n",
            b"open scoped Matrix ComplexOrder BigOperators InnerProductSpace\n",
        ),
        ("M28-SOURCE", "M28Expected"): (
            b"open scoped Matrix ComplexOrder BigOperators\n",
            b"open scoped Matrix ComplexOrder BigOperators\nopen scoped Fint\n",
        ),
    }.get((owner, fixture))
    if edit is None:
        return False
    before, after = edit
    return original.count(before) == 1 and repaired == original.replace(before, after, 1)


def matches_m34_namespace_qualification(original, repaired):
    before = b"open ComplexInnerProductSpace Fintype Gf GeneralLinearGroup Matrix Module NumberField\n"
    after = b"open ComplexInnerProductSpace Fintype Gf Matrix.GeneralLinearGroup Matrix Module NumberField\n"
    return original.count(before) == 1 and repaired == original.replace(before, after, 1)


def authenticate_m35_receiver(head, active_blob):
    # The first receiver change and the M50 scale transport were integrated together.
    first = M50_POPULATION_R3_REPAIR
    if git("merge-base", first, head).decode().strip() != first:
        require(active_blob == M35_RECEIVER_ORIGINAL, "M35 receiver lacks its Round 3 ancestry")
        return None
    predecessor = revision(first + "^1")
    require(revision(f"{predecessor}:{M35_RECEIVER}") == M35_RECEIVER_ORIGINAL
            and revision(f"{first}:{M35_RECEIVER}") == M35_RECEIVER_R3,
            "M35 receiver Round 3 binding differs")
    result = {"predecessor": predecessor, "historical_blob": M35_RECEIVER_ORIGINAL,
              "repair": first, "effective_blob": M35_RECEIVER_R3}
    if git("merge-base", M35_CAST_REPAIR, head).decode().strip() != M35_CAST_REPAIR:
        require(active_blob == M35_RECEIVER_R3, "M35 receiver lacks its cast repair ancestry")
        return result
    require(revision(M35_CAST_REPAIR + "^1") == M35_CAST_PARENT
            and git("merge-base", first, M35_CAST_PARENT).decode().strip() == first
            and git("diff", "--name-status", "--no-renames", M35_CAST_PARENT, M35_CAST_REPAIR)
            .decode().splitlines() == [f"M\t{M35_RECEIVER}"]
            and revision(f"{M35_CAST_PARENT}:{M35_RECEIVER}") == M35_RECEIVER_R3
            and revision(f"{M35_CAST_REPAIR}:{M35_RECEIVER}") == active_blob == M35_RECEIVER_CAST,
            "M35 receiver cast repair binding differs")
    before = git("show", f"{M35_CAST_PARENT}:{M35_RECEIVER}")
    push = b"    push_cast\n"
    exact = b"    exact htrace.symm\n"
    normalized = b"    simpa only [ls, Complex.ofReal_mul, Complex.ofReal_natCast] using htrace.symm\n"
    require(before.count(push) == before.count(exact) == 1
            and git("show", f"{head}:{M35_RECEIVER}") == before.replace(push, b"").replace(exact, normalized),
            "M35 receiver changed beyond normalization of the copy trace")
    return {**result, "intermediate_repair": first, "intermediate_blob": M35_RECEIVER_R3,
            "cast_parent": M35_CAST_PARENT, "repair": M35_CAST_REPAIR, "effective_blob": active_blob}


def authenticate_m55_invariants(head, active_blob):
    if git("merge-base", M55_INTEGRATION, head).decode().strip() != M55_INTEGRATION:
        require(active_blob == M55_INVARIANTS_ORIGINAL, "M55 explicit clearing lacks integration ancestry")
        return None
    predecessor = revision(M55_INTEGRATION + "^1")
    inputs = "integration-20261209/INPUTS.json"
    require(revision(f"{predecessor}:{M55_INVARIANTS}") == M55_INVARIANTS_ORIGINAL
            and active_blob == M55_INVARIANTS_EXPLICIT
            and git("merge-base", M55_DONOR, head).decode().strip() == M55_DONOR
            and revision(f"{M55_INTEGRATION}:{PREFIX}{inputs}") == revision(f"{head}:{PREFIX}{inputs}"),
            "M55 explicit clearing ancestry or inventory differs")
    inventory = frozen_json(M55_INTEGRATION, inputs)
    for path, blob in {**M55_CLEARING, M55_INVARIANTS: active_blob}.items():
        rows = [row for row in inventory["paths"] if row["path"] == path]
        require(rows == [{"path": path, "mode": "100644", "donor": M55_DONOR, "donor_blob": blob,
                          "accepted_blob": blob, "resolution": "exact_donor_postimage"}]
                and revision(f"{M55_DONOR}:{path}") == revision(f"{M55_INTEGRATION}:{path}")
                == revision(f"{head}:{path}") == blob, f"M55 exact clearing donor differs: {path}")
    return {"predecessor": predecessor, "historical_blob": M55_INVARIANTS_ORIGINAL,
            "repair": M55_INTEGRATION, "effective_blob": active_blob, "donor": M55_DONOR,
            "helper_blobs": dict(M55_CLEARING)}


def authenticate_intake_source(head, source, frozen_blob, owner):
    active_blob = revision(f"{head}:{source}")
    if source in REPAIRED_INTAKE_SOURCES:
        return authenticate_repaired_intake(REPO, head, source, frozen_blob, owner)
    if source == M35_RECEIVER:
        require((owner, frozen_blob) == ("M35-PHYSICAL-BLOCKS-RECEIVER", M35_RECEIVER_ORIGINAL),
                "M35 receiver owner or original freeze differs")
        return authenticate_m35_receiver(head, active_blob)
    if source == M55_INVARIANTS:
        require((owner, frozen_blob) == ("M55", M55_INVARIANTS_ORIGINAL),
                "M55 invariant owner or original freeze differs")
        return authenticate_m55_invariants(head, active_blob)
    if (owner, source, frozen_blob) != ("M50-POPULATION", M50_POPULATION_SOURCE, M50_POPULATION_R19_BLOB):
        require(active_blob == frozen_blob, f"{owner} candidate source differs: {source}")
        return None
    require(active_blob in (frozen_blob, M50_POPULATION_R3_BLOB), f"{owner} candidate source differs: {source}")
    repair = M50_POPULATION_R3_REPAIR
    repaired_ancestry = git("merge-base", repair, head).decode().strip() == repair
    if active_blob == frozen_blob:
        require(not repaired_ancestry, "M50 historical source cannot replace the reviewed successor")
        return None
    predecessor = revision(f"{repair}^1")
    require(repaired_ancestry
            and revision(f"{predecessor}:{source}") == frozen_blob
            and revision(f"{repair}:{source}") == active_blob,
            "M50 population repair ancestry or source identity differs")
    before = git("show", f"{predecessor}:{source}")
    after = git("show", f"{repair}:{source}")
    anchor = "  obtain ⟨hx2,hsq,A,ha0,ha1,hae,hall⟩ := hx\n".encode("utf-8")
    insertion = "  have hscale : (1e6 : ℝ) = (10 : ℝ) ^ 6 := by norm_num\n".encode("utf-8")
    insertion += b"  simp only [hscale] at hsq hae hall\n"
    require(before.count(anchor) == 1 and after == before.replace(anchor, anchor + insertion, 1),
            "M50 population repair changed more than the reviewed scale transport")
    return {"predecessor": predecessor, "repair": repair,
            "historical_blob": frozen_blob, "effective_blob": active_blob}


def authenticate_research_intake(head, record, source_transitions=None):
    freeze = record["expected_freeze"]
    parent = record["expected_parent"]
    path = expected_repo_path(record["expected_file"])
    owner = record["owner"]
    require(git("rev-list", "--parents", "-n", "1", freeze).decode().split() ==
            [freeze, parent], f"{owner} expected-source freeze parent differs")
    require(git("merge-base", freeze, head).decode().strip() == freeze,
            f"{owner} expected-source freeze is not an ancestor")
    require(git("diff", "--name-status", "--no-renames", parent, freeze).decode().splitlines() ==
            [f"A\t{path}"], f"{owner} freeze changed more than its expected statements")
    require(revision(f"{freeze}:{path}") == record["expected_blob"],
            f"{owner} original expected-source blob differs")
    repair = record.get("expected_notation_scope_repair")
    namespace_repair = record.get("expected_namespace_repair")
    require(namespace_repair is None or (repair is not None and
            (owner, record["expected_file"]) == ("M34-ACTUAL-ARCHIVE", "M34ActualArchiveExpected")),
            "unexpected namespace repair owner, fixture or predecessor")
    projection_repair = record.get("expected_projection_scalar_repair")
    require(repair is None or projection_repair is None, f"{owner} has incompatible fixture repairs")
    projection_instance_repair = record.get("expected_projection_instance_repair")
    require(projection_instance_repair is None or
            (projection_repair is not None and (owner, record["expected_file"]) ==
             ("M47-DIRECT-S3", "M47DirectS3Expected")),
            "unexpected projection-instance repair owner or fixture")
    actual_trace_repair = record.get("expected_actual_trace_carrier_repair")
    require(actual_trace_repair is None or
            (projection_repair is not None and projection_instance_repair is None and
             (owner, record["expected_file"]) == ("M42-ACTUAL-DATA-TRACE", "M42ActualTraceExpected")),
            "unexpected actual-trace carrier repair")
    range_repair = record.get("expected_projection_range_repair")
    require(range_repair is None or projection_instance_repair is not None,
            f"{owner} general projection repair requires its frozen carrier repair")
    if projection_repair is not None:
        require((owner, record["expected_file"]) in {
            ("M42-ACTUAL-DATA-TRACE", "M42ActualTraceExpected"),
            ("M47-DIRECT-S3", "M47DirectS3Expected"),
        }, "unexpected projection scalar repair owner or fixture")
        repair = projection_repair
    if repair is not None:
        repaired_freeze = repair["freeze"]
        repaired_parent = repair["parent"]
        require(git("rev-list", "--parents", "-n", "1", repaired_freeze).decode().split() ==
                [repaired_freeze, repaired_parent], f"{owner} repaired fixture parent differs")
        require(git("merge-base", freeze, repaired_parent).decode().strip() == freeze
                and git("merge-base", repaired_freeze, head).decode().strip() == repaired_freeze,
                f"{owner} repaired fixture is outside original freeze ancestry")
        require(git("diff", "--name-status", "--no-renames", repaired_parent, repaired_freeze)
                .decode().splitlines() == [f"M\t{path}"], f"{owner} repair changed more than its fixture")
        active_repair = namespace_repair or actual_trace_repair or range_repair or projection_instance_repair or repair
        require(revision(f"{repaired_parent}:{path}") == record["expected_blob"]
                and revision(f"{repaired_freeze}:{path}") == repair["blob"]
                and revision(f"{head}:{path}") == active_repair["blob"],
                f"{owner} repaired fixture source bytes differ")
        expected = git("show", f"{freeze}:{path}")
        after = git("show", f"{repaired_freeze}:{path}")
        if projection_repair is None:
            require(matches_reviewed_fixture_notation(owner, record["expected_file"], expected, after),
                    f"{owner} fixture differs from the reviewed notation edit")
        elif owner == "M42-ACTUAL-DATA-TRACE":
            anchor = b".range.starProjection (z j)"
            annotated = ".range.starProjection (𝕜 := ℂ) (z j)".encode("utf-8")
            require(expected.count(anchor) == 2 and after == expected.replace(anchor, annotated),
                    f"{owner} fixture changes more than two explicit projection scalars")
        else:
            scope_anchor = b"open scoped InnerProductSpace Matrix BigOperators ComplexOrder\n"
            scoped = b"open scoped InnerProductSpace Matrix BigOperators ComplexOrder Fint\n"
            projection_anchor = b".range.starProjection x"
            annotated = ".range.starProjection (𝕜 := ℂ) x".encode("utf-8")
            require(expected.count(scope_anchor) == 1 and expected.count(projection_anchor) == 1
                    and after == expected.replace(scope_anchor, scoped).replace(projection_anchor, annotated),
                    f"{owner} fixture changes more than the retained finite-group scope and complex scalar")
        if projection_instance_repair is not None:
            second_parent = projection_instance_repair["parent"]
            second_freeze = projection_instance_repair["freeze"]
            require(git("rev-list", "--parents", "-n", "1", second_freeze).decode().split() ==
                    [second_freeze, second_parent], f"{owner} carrier repair parent differs")
            require(git("merge-base", repaired_freeze, second_parent).decode().strip() == repaired_freeze
                    and git("merge-base", second_freeze, head).decode().strip() == second_freeze,
                    f"{owner} carrier repair is outside first repair ancestry")
            require(git("diff", "--name-status", "--no-renames", second_parent, second_freeze)
                    .decode().splitlines() == [f"M\t{path}"],
                    f"{owner} carrier repair changed more than its fixture")
            require(revision(f"{second_parent}:{path}") == repair["blob"]
                    and revision(f"{second_freeze}:{path}") == projection_instance_repair["blob"],
                    f"{owner} carrier repair fixture source differs")
            binder = "def HalfSpectrum : Prop :=\n  ∀ {P} (D : Data P),\n".encode("utf-8")
            instance = ("    letI : AddCommGroup D.ramifiedColumns := "
                        "Module.addCommMonoidToAddCommGroup ℂ\n").encode("utf-8")
            projection = ("∀ x : D.rows, ((finrank ℂ D.Column : ℝ) / (2 * D.rowDim)) * "
                          "‖H.starProjection x‖").encode("utf-8")
            explicit_projection = projection.replace(b"H.starProjection x",
                "H.starProjection (𝕜 := ℂ) x".encode("utf-8"))
            require(after.count(binder) == after.count(projection) == 1 and
                    git("show", f"{second_freeze}:{path}") ==
                    after.replace(binder, binder + instance).replace(projection, explicit_projection),
                    f"{owner} carrier repair extends beyond the two canonical instance selections")
            repaired_freeze = second_freeze
        if range_repair is not None:
            parent, next_freeze = range_repair["parent"], range_repair["freeze"]
            require(git("rev-list", "--parents", "-n", "1", next_freeze).decode().split()
                    == [next_freeze, parent]
                    and revision(f"{parent}:{path}") == projection_instance_repair["blob"]
                    and revision(f"{next_freeze}:{path}") == range_repair["blob"],
                    f"{owner} range projection freeze identity differs")
            for ancestor, descendant in ((repaired_freeze, parent), (next_freeze, head)):
                require(git("merge-base", ancestor, descendant).decode().strip() == ancestor,
                        f"{owner} range projection freeze ancestry differs")
            require(git("diff", "--name-status", "--no-renames", parent, next_freeze).decode().splitlines()
                    == [f"M\t{path}"], f"{owner} range projection freeze changed more than its fixture")
            previous = git("show", f"{repaired_freeze}:{path}")
            direct = "(D.projectedPoincare s).range.starProjection (𝕜 := ℂ) x".encode()
            generic = ("(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) x) "
                       "(D.projectedPoincare s).range").encode()
            require(previous.count(direct) == 1
                    and git("show", f"{next_freeze}:{path}") == previous.replace(direct, generic),
                    f"{owner} range projection freeze must only specialize the generic submodule projection")
            repaired_freeze = next_freeze
        if actual_trace_repair is not None:
            parent, next_freeze = actual_trace_repair["parent"], actual_trace_repair["freeze"]
            require(range_repair is None
                    and git("rev-list", "--parents", "-n", "1", next_freeze).decode().split() ==
                    [next_freeze, parent]
                    and revision(f"{parent}:{path}") == repair["blob"]
                    and revision(f"{next_freeze}:{path}") == actual_trace_repair["blob"],
                    f"{owner} trace carrier freeze identity differs")
            for ancestor, descendant in ((repaired_freeze, parent), (next_freeze, head)):
                require(git("merge-base", ancestor, descendant).decode().strip() == ancestor,
                        f"{owner} trace carrier freeze ancestry differs")
            require(git("diff", "--name-status", "--no-renames", parent, next_freeze)
                    .decode().splitlines() == [f"M\t{path}"], f"{owner} trace carrier freeze changed more than its fixture")
            previous = git("show", f"{repaired_freeze}:{path}")
            binder = "def RamifiedTrace : Prop :=\n  ∀ {P} (D : Data P),\n".encode()
            instance = ("    letI : AddCommGroup D.ramifiedColumns := "
                        "Module.addCommMonoidToAddCommGroup ℂ\n").encode()
            expected = previous
            require(expected.count(binder) == 1, f"{owner} trace carrier binder differs")
            expected = expected.replace(binder, binder + instance)
            for carrier in ("(D.goodProjTranslate s ∘ₗ D.poincare).range", "(D.projectedPoincare s).range"):
                direct = (carrier + ".starProjection (𝕜 := ℂ) (z j)").encode()
                generic = ("(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) " + carrier).encode()
                require(expected.count(direct) == 1, f"{owner} trace projection differs")
                expected = expected.replace(direct, generic)
            require(git("show", f"{next_freeze}:{path}") == expected,
                    f"{owner} trace carrier repair changed a frozen proposition beyond instance selection")
            repaired_freeze = next_freeze
        if namespace_repair is not None:
            namespace_parent = namespace_repair["parent"]
            namespace_freeze = namespace_repair["freeze"]
            require(git("rev-list", "--parents", "-n", "1", namespace_freeze).decode().split() ==
                    [namespace_freeze, namespace_parent], "M34 namespace freeze parent differs")
            require(git("merge-base", repaired_freeze, namespace_parent).decode().strip() == repaired_freeze
                    and git("merge-base", namespace_freeze, head).decode().strip() == namespace_freeze,
                    "M34 namespace freeze is outside the spacing repair ancestry")
            require(git("diff", "--name-status", "--no-renames", namespace_parent, namespace_freeze)
                    .decode().splitlines() == [f"M\t{path}"], "M34 namespace freeze changed more than its fixture")
            require(revision(f"{namespace_parent}:{path}") == repair["blob"]
                    and revision(f"{namespace_freeze}:{path}") == namespace_repair["blob"],
                    "M34 namespace freeze fixture bytes differ")
            require(matches_m34_namespace_qualification(after, git("show", f"{namespace_freeze}:{path}")),
                    "M34 namespace freeze changed more than the Matrix.GeneralLinearGroup qualification")
            repaired_freeze = namespace_freeze
        freeze = repaired_freeze
    else:
        require(revision(f"{head}:{path}") == record["expected_blob"], f"{owner} expected-source blob differs")
    for source, blob in record["source_blobs"].items():
        transition = authenticate_intake_source(head, source, blob, owner)
        if transition is not None and source_transitions is not None:
            source_transitions[source] = transition
    if owner == "M34-LOCAL-LETTERS":
        original_file = "verification/step4-pr333/expected/M34LocalLettersExpected.lean"
        original_freeze = "c78b85b6e4642e192d43c82f312214e6ebcbb771"
        original_parent = "40a6e28132da9ba0c2ddec874d62e709de368895"
        original_blob = "9300b57edc4ac1aeea975e552f2813be8d6d71f3"
        require(path == "verification/step4-pr333/expected/M34LocalLettersCompactExpected.lean" and freeze == "00b27deb323cb2d5d04caa4d7c5ac9f84db1613c"
                and parent == "3ccb46ef61fddf65587ca01aa7d1833bd8133ae0" and record["expected_blob"] == "4e14aa42851b3380896628d22992f6827693e252",
                "M34 compact fixture identity differs")
        require(git("rev-list", "--parents", "-n", "1", original_freeze).decode().split() ==
                [original_freeze, original_parent] and
                git("diff", "--name-status", "--no-renames", original_parent, original_freeze).decode().splitlines() ==
                [f"A\t{original_file}"], "M34 historical fixture freeze differs")
        require(revision(f"{original_freeze}:{original_file}") ==
                revision(f"{head}:{original_file}") == original_blob and
                git("merge-base", original_freeze, parent).decode().strip() == original_freeze,
                "M34 historical fixture provenance differs")
        original = git("show", f"{original_freeze}:{original_file}")
        opening = b'open Zeta23Arithmetic.Research.Step4Compression.Continuation\n'
        witness = b'\nattribute [local instance] m34ResidueFintype\n'
        require(original.count(opening) == 1 and
                git("show", f"{freeze}:{path}") == original.replace(opening, opening + witness, 1),
                "M34 compact fixture changed the historical seven propositions")
    if record["expected_file"] == "M55EndPeriodSetExpected":
        (source,) = record["source_blobs"]
        archive = record["source_archive"]
        archive_source = f"{archive['commit']}:{source}"
        require(revision(archive_source) == archive["blob"], "Archived M55 end-period source differs")
        before = git("show", archive_source)
        marker = b"/-- Source-matched finite evaluation with the tidy support fixed first.\n"
        added = b"set_option maxHeartbeats 4000000 in\n"
        require(before.count(marker) == 1, "M55 end-period declaration marker differs")
        require(git("show", f"{head}:{source}") == before.replace(marker, added + marker, 1),
                "M55 end-period repair extends beyond the scoped heartbeat option")
    return freeze


def m48_retained_attributed_source(path, scope, staged_intake):
    return (scope == "continuation-m48-attributed-short-source"
            and path == "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean"
            and path in staged_intake["attributed_modules"])



def m49_m50_retained_attributed_source(path, scope, staged_intake):
    pinned = {
        "continuation-m49-attributed-handoff-source": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M22AttributedGeneratorRefactor.lean",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean",
        },
        "continuation-m50-attributed-handoff-source": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M22AttributedGeneratorRefactor.lean",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24AttributedShortNormalization.lean",
        },
    }
    return path in pinned.get(scope, ()) and path in staged_intake["attributed_modules"]



def authenticate_m15_coverage_source(head):
    path = M15_COVERAGE_SOURCE
    require(revision(f"{M39_HEAD}:{path}") == M15_COVERAGE_SOURCE_OLD_BLOB,
            "historical M15 coverage candidate differs")
    require(revision(f"{head}:{path}") == M15_COVERAGE_SOURCE_BLOB,
            "active M15 coverage candidate differs")
    before, after = (git("show", f"{node}:{path}") for node in (M39_HEAD, head))
    scope_line = b"open scoped Matrix ComplexOrder BigOperators\n"
    require(before.count(scope_line) == 1
            and before.replace(scope_line, b"open scoped Matrix ComplexOrder BigOperators Fint\n") == after,
            "M15 coverage candidate correction must only activate Fint")


def authenticate_actual_height_adapter(head):
    path = "Zeta23Arithmetic/Research/Step4Compression/S4Q/ActualHeight.lean"
    archive_blob = "7bf7c7ea125e25e1f5b03d30d70d24caca4495c6"
    active_blob = "4138f89d90c54da6ff9bebd46cf36b4815912b34"
    require(revision(f"{M39_HEAD}:{path}") == archive_blob, "archived S4Q height source differs")
    require(revision(f"{head}:{path}") == active_blob, "active S4Q height adapter differs")
    archive = git("show", f"{M39_HEAD}:{path}")
    active = git("show", f"{head}:{path}")
    start = b"  have hdim : "
    end = b"\nend Zeta23Arithmetic.Research.Step4Compression.S4Q\n"
    declaration = b"/-- The original one-determinant input"
    require(archive.count(declaration) == active.count(declaration) == 1
            and archive.count(start) == active.count(start) == 1
            and archive.split(declaration, 1)[1].split(start, 1)[0]
            == active.split(declaration, 1)[1].split(start, 1)[0]
            and archive.endswith(end) and active.endswith(end),
            "S4Q height update must preserve the frozen statement")


def authenticate_retained_core_sources(head, epoch, scope, staged_intake):
    pins = RESEARCH_INTAKES.get(scope, {}).get("retained_core_blobs", {})
    require(not pins or epoch == "compact", "Retained core sources require the compact epoch")
    retained = {}
    for path, current_blob in sorted(pins.items()):
        retained_rebase_definition = (
            path == "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean"
            and path in staged_intake["definition_modules"]
            and scope in {
                "continuation-m50-population-attributed",
                "continuation-m50-attributed-handoff-source",
                "continuation-m51-m50-handoff-attributed",
                "continuation-m50-tagged-selector-attributed",
                "continuation-m50-wide-rebase-attributed",
            }
        )
        retained_completion_definition = (
            path == "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25CompletionDefinitions.lean"
            and path in staged_intake["definition_modules"]
            and scope in {"continuation-m28-paid-source-attributed",
                          "continuation-m48-fixed-prefix-bridge",
                          "continuation-m49-remaining-receivers-attributed",
                          "continuation-m49-attributed-handoff-source",
                          "continuation-m50-attributed-handoff-source"}
        )
        retained_core = ((path in staged_intake["candidate_modules"] or retained_rebase_definition
                          or retained_completion_definition) and path not in staged_intake["attributed_modules"])
        require((retained_core or m48_retained_attributed_source(path, scope, staged_intake)
                 or m49_m50_retained_attributed_source(path, scope, staged_intake))
                and path not in RESEARCH_SOURCE_SCOPES, f"Source is outside the retained scope: {path}")
        if path == "Zeta23Arithmetic/Research/Step4Compression/Continuation/M22AttributedGeneratorRefactor.lean" and m49_m50_retained_attributed_source(
                path, scope, staged_intake):
            archived_blob = frozen_json(M39_HEAD, "M15_M22_INTAKE.json")["file_blobs"][path]
            require(current_blob == archived_blob, "M22 attributed source must match the original ledger")
        else:
            archived_blob = staged_intake["file_blobs"][path]
        require(revision(f"{M39_HEAD}:{path}") == archived_blob, f"Archived core source differs: {path}")
        require(revision(f"{head}:{path}") == current_blob, f"Retained core source differs: {path}")
        retained[path] = {"archived_blob": archived_blob, "source_blob": current_blob}
    return retained


def select_scope(candidates, extension, intake, registry, epoch, scope):
    key = (epoch, scope)
    require(key in ROOT_COUNTS, "unsupported epoch and scope")
    declarations = candidates["units"] + candidates["partial_receivers"] + candidates["helper_checks"] + extension["roots"]
    roots = [r for r in declarations if r["epoch"] == epoch and r.get("replay_scope", "original") == scope]
    if scope == "source-joins":
        require(not roots, "unexpected preassigned native join scope")
        units = {"S5.00a", "S5.00b"}
        joins = {u["unit_id"]: u for u in registry["units"] if u["unit_id"] in units}
        require(set(joins) == units and all(u["role"] == "REQUIRED_SOURCE_JOIN_PROOF"
                                            and u["support_release_required"] for u in joins.values()),
                "changed required native source joins")
        roots = [r for r in candidates["units"] if r["epoch"] == epoch and r["unit_id"] in units]
        require({r["unit_id"] for r in roots} == units and all(
            r["root"] == joins[r["unit_id"]]["planned_root"] and r["file"] == joins[r["unit_id"]]["planned_file"]
            for r in roots), "native source-join candidates differ from frozen contracts")
    if scope == GWIN02_SCOPE:
        require(not roots, "unexpected preassigned GWIN.02 scope")
        contracts = [u for u in registry["units"] if u["unit_id"] == "GWIN.02"]
        require(len(contracts) == 1 and contracts[0]["role"] == "SUPPORT_PROOF"
                and contracts[0]["support_release_required"]
                and (contracts[0]["planned_root"], contracts[0]["planned_file"]) ==
                (GWIN02_ROOT, GWIN02_SOURCE), "GWIN.02 is not the mandatory frozen support proof")
        roots = [r for r in candidates["units"] if r["unit_id"] == "GWIN.02"]
        require(len(roots) == 1 and roots[0]["epoch"] == "compact"
                and roots[0].get("replay_scope", "original") == "original"
                and roots[0]["status"] == "CANDIDATE_UNCOMPILED"
                and (roots[0]["root"], roots[0]["file"], roots[0]["expected"]) ==
                (GWIN02_ROOT, GWIN02_SOURCE, GWIN02_EXPECTED), "GWIN.02 frozen candidate differs")
    if scope == SLACK_SCOPE:
        require(not roots, "unexpected preassigned S34S.01 scope")
        contracts = [u for u in registry["units"] if u["unit_id"] == "S34S.01"]
        require(len(contracts) == 1 and contracts[0]["role"] == "SUPPORT_PROOF"
                and contracts[0]["support_release_required"]
                and (contracts[0]["planned_root"], contracts[0]["planned_file"]) == (SLACK_ROOT, SLACK_SOURCE),
                "S34S.01 is not the mandatory frozen support proof")
        roots = [r for r in candidates["units"] if r["unit_id"] == "S34S.01"]
        require(len(roots) == 1 and roots[0]["epoch"] == "generic"
                and roots[0].get("replay_scope", "original") == "original"
                and roots[0]["status"] == "CANDIDATE_UNCOMPILED"
                and (roots[0]["root"], roots[0]["file"], roots[0]["expected"]) ==
                (SLACK_ROOT, SLACK_SOURCE, SLACK_EXPECTED), "S34S.01 frozen candidate differs")
    if scope in RESEARCH_INTAKES:
        require(not roots, "Frozen registry unexpectedly contains supplemental research roots")
        record = RESEARCH_INTAKES[scope]
        roots = [
            {"root": root, "expected": expected, "expected_file": record["expected_file"],
             "file": source, "owner": record["owner"], "scope": scope, "proof_authority": False,
             "status": "RESEARCH_CANDIDATE_UNCOMPILED",
             "expected_provenance": record.get(
                 "expected_provenance", f"{record['owner']}_PAPER_DERIVATION_SEPARATELY_STATED")}
            for root, (expected, source) in record["roots"].items()
        ]
    root_names = {r["root"] for r in roots}
    require(len(roots) == len(root_names) == ROOT_COUNTS[key], "replay root denominator")
    require(all(r["proof_authority"] is False for r in roots), "unexpected root authority")

    fragments = []
    if key == ("compact", "continuation"):
        fragments = [r for r in intake["compile_only_fragments"] if r["root"] not in root_names]
    require(not fragments, "unexpected unupgraded fragment at the preserved pin")

    targets = [
        unit for unit in registry["units"]
        if scope == "original"
        and unit["implementation_status"] == "TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED"
        and epoch == ("native" if "/Native/" in unit["target_definition_file"] else "compact")
    ]
    require(len(targets) == DEFINITION_COUNTS.get(key, 0), "replay definition denominator")
    return roots, fragments, targets


def direct_elaboration_profile(epoch, lakefile):
    """Bind the direct compiler options to the exact Lake configuration."""
    require(epoch in COMPACT_EPOCHS or epoch in {"generic", "native"}, "unknown compiler epoch")
    profile = "compact" if epoch in COMPACT_EPOCHS else "host"
    digest = hashlib.sha256(lakefile).hexdigest()
    require(digest == REPLAY_LAKEFILE_SHA256[profile], f"unexpected replay Lake configuration for {profile}")
    stack = ["--tstack=400000"] if profile == "compact" else []
    package = [*stack, "-DmaxHeartbeats=800000"]
    arithmetic = [*stack, "-DmaxHeartbeats=4000000"] if profile == "compact" else package
    options = {"lakefile_sha256": digest, "package": package, "arithmetic": arithmetic}
    if epoch == "compact":
        # The direct compiler does not inherit lean_lib options from Lake.
        # Use the same settings as lake build for retained prerequisites
        # (including RightDerivatives), without changing Step 4 candidates.
        options["arithmetic_prerequisites"] = [
            *arithmetic, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true",
        ]
    return options


def direct_elaboration_args(path, profile):
    if ("arithmetic_prerequisites" in profile
            and (path.startswith(("Zeta23Arithmetic/Lib/", "Zeta23Arithmetic/New/"))
                 or path in {"Zeta23Arithmetic.lean", "Zeta23Arithmetic/NativePrincipal.lean"})):
        return profile["arithmetic_prerequisites"]
    # Standalone expected fixtures receive the package budget.
    arithmetic = path == "Zeta23Arithmetic.lean" or path.startswith("Zeta23Arithmetic/")
    return profile["arithmetic"] if arithmetic else profile["package"]


# Run 48449061559 exhausted the arithmetic default at M22:54. Keep the
# M15–M22 intake bytes unchanged and use the finite PeriodTraceWitness
# budget only for this exact attributed source in its four permitted lanes.
M22_ATTRIBUTED_SHA256 = "52d37bed6543b3f7d9fbc7774da8f99250e9b6145466b9800da9a7430f80041d"
M22_ATTRIBUTED_SCOPES = {
    "continuation-attributed", "continuation-intake-attributed",
    "continuation-m49-attributed-handoff-source", "continuation-m50-attributed-handoff-source",
}


def replay_elaboration_profile(epoch, scope, lakefile):
    profile = direct_elaboration_profile(epoch, lakefile)
    if epoch == "compact" and scope in M22_ATTRIBUTED_SCOPES:
        profile["attributed_m22"] = {
            "path": M22_ATTRIBUTED_SOURCE, "sha256": M22_ATTRIBUTED_SHA256,
            "args": ["--tstack=400000", "-DmaxHeartbeats=16000000"],
        }
    return profile


def replay_module_args(path, profile, stage):
    if path != M22_ATTRIBUTED_SOURCE or "attributed_m22" not in profile:
        return direct_elaboration_args(path, profile)
    override = profile["attributed_m22"]
    require(profile["lakefile_sha256"] == REPLAY_LAKEFILE_SHA256["compact"]
            and override["path"] == path and override["sha256"] == M22_ATTRIBUTED_SHA256
            and hashlib.sha256((stage / path).read_bytes()).hexdigest() == M22_ATTRIBUTED_SHA256
            and override["args"] == ["--tstack=400000", "-DmaxHeartbeats=16000000"],
            "attributed M22 replay resource or source identity differs")
    return override["args"]


def tracked_inventory(stage):
    return {
        p.relative_to(stage).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in stage.rglob("*.lean")
        if ".lake" not in p.relative_to(stage).parts
    }


def permitted_source(path, epoch, scope, staged_intake, retained_core=()):
    if path in M55_CLEARING and (epoch, scope) != ("compact", M55_FULL_SCOPE):
        return False
    retained = (epoch == "compact" and path in retained_core
                and path in RESEARCH_INTAKES.get(scope, {}).get("retained_core_blobs", {})
                and (path not in staged_intake["attributed_modules"]
                     or m48_retained_attributed_source(path, scope, staged_intake)
                     or m49_m50_retained_attributed_source(path, scope, staged_intake)))
    return ((epoch == "calibration" or path != CALIBRATION_FILE)
            and (RESEARCH_SOURCE_SCOPES.get(path, scope) == scope
                 or path in RESEARCH_SHARED_SOURCES.get(scope, ()))
            and (intake_permitted(path, scope, staged_intake) or retained))


def select_real_exponent_successor(roots, registry, record):
    unit = "S5.04d::fixed-j-subpower"
    require(record["schema"] == "STEP4_CONTRACT_SUCCESSOR_V1"
            and record["claim"] == "RH_OPEN" and record["unit_id"] == unit
            and record["contract_version"] == unit + "@v2-real", "unexpected S5.04d successor")
    legacy = record["legacy"]
    require(legacy["status"] == "BLOCKED_NATURAL_EXPONENT", "unexpected S5.04d historical disposition")
    archived = [row for row in registry["units"] if row["unit_id"] == unit]
    require(len(archived) == 1 and archived[0]["role"] == "CONDITIONAL_PROOF"
            and archived[0]["support_release_required"] is True
            and archived[0]["planned_root"] == legacy["root"]
            and archived[0]["planned_file"] == legacy["planned_file"], "S5.04d historical contract differs")
    selected = [root for root in roots if root.get("unit_id") == unit]
    require(len(selected) == 1, "S5.04d historical candidate cardinality differs")
    original = selected[0]
    require(original["epoch"] == "native" and original["owner"] == record["owner"]
            and original["root"] == legacy["root"] and original["expected"] == legacy["expected"]
            and expected_name(original) == legacy["expected_file"]
            and set(record["source_blobs"]) == {original["file"]}, "S5.04d historical candidate differs")
    require(record["root"] not in {root["root"] for root in roots}
            and record["expected"] != legacy["expected"]
            and record["expected_file"] != legacy["expected_file"], "S5.04d successor must have separate identities")
    replacement = {
        **original, "root": record["root"], "expected": record["expected"],
        "expected_file": record["expected_file"], "expected_provenance": record["contract_version"],
        "status": "VERSIONED_CONTRACT_CANDIDATE_UNCOMPILED", "contract_version": record["contract_version"],
    }
    return [replacement if root is original else root for root in roots]


def materialize(source, destination):
    require(not destination.exists(), f"overwrites staged source: {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(source)


def authenticate_shared_sources(head, scope, source_transitions):
    shared_sources = {}
    for path in RESEARCH_SHARED_SOURCES.get(scope, ()):
        provider = RESEARCH_INTAKES[RESEARCH_SOURCE_SCOPES[path]]
        # Authenticate the whole provider at HEAD. Only the requested file
        # belongs to this stage (M54 takes M53EmptyCompletion alone).
        provider_transitions = {}
        authenticate_research_intake(head, provider, provider_transitions)
        if path in provider_transitions:
            source_transitions[path] = provider_transitions[path]
        shared_sources[path] = source_transitions.get(path, {}).get("effective_blob", provider["source_blobs"][path])
    return shared_sources


def verify_transition_stage(head, stage, transitions):
    paths = set(transitions)
    if M55_INVARIANTS in transitions:
        require(transitions[M55_INVARIANTS]["helper_blobs"] == M55_CLEARING,
                "M55 clearing dependencies differ")
        paths.update(M55_CLEARING)
    for path in sorted(paths):
        staged = stage / path
        require(staged.is_file() and not staged.is_symlink()
                and staged.read_bytes() == git("show", f"{head}:{path}"),
                f"stage differs from the exact reviewed successor source: {path}")


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def parse_report(check, out, root):
    return parse_axiom_report(root, (out / f"{check.stem}.log").read_text(encoding="utf-8"))


LITERAL_PREIMAGE_SOURCE = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M24LiteralDataPreimage.lean"
LITERAL_PREIMAGE_BLOB = "ab7e1ce8ba9bffbf27c5837a88b2e2bc8eb00405"

REPAIR_PREFLIGHTS = {
    "continuation-m50-population-attributed": ("Continuation/M50Population.lean",),
    "continuation-m43-actual-isotypic-attributed": ("Continuation/M43ActualBlocks.lean",),
    "continuation-m35-physical-blocks-receiver-attributed": ("Continuation/M35PhysicalBlocks.lean",),
    "continuation-m48-actual-prefix": ("Continuation/M48ActualPrefix.lean",),
    "continuation-m48-m49-tagged-handoff": ("Continuation/M49FixedCompletion.lean",),
    "continuation-m49-fixed-height": ("Continuation/M49FixedCompletion.lean", "Continuation/M49HeightReceipts.lean"),
    "continuation-m49-remaining-receivers-attributed": ("Continuation/M49QuotientReceipt.lean",),
    "continuation-m28-paid-source-attributed": ("Continuation/M25CommonCompletion.lean", "Continuation/M25AggregateComposition.lean"),
    "continuation-intake-core": ("Continuation/M24LiteralDataPreimage.lean", "Continuation/M26StrongResidual.lean"),
    "continuation-intake-attributed": ("Continuation/M24AttributedShortNormalization.lean",),
    "continuation-m42-m47-direct-s3-attributed": ("Continuation/M47DirectSpectral.lean",),
    "continuation-m47-physical-covariance-attributed": ("Continuation/M47CovarianceReceipt.lean",),
    "continuation-m35-actual-physical-attributed": ("Continuation/M35PhysicalEnergy.lean",),
    "compact-support-gamma-slack": ("S34Slack/RebaseReceivers.lean",),
}

LEAN_ERROR = re.compile(
    r"(?m)^[^\n]+?:\d+:\d+:\s*error(?:\([^()\r\n]+\)|\[[^\]\r\n]+\])?:[^\n]*"
)


def failure_excerpt(log):
    """Report every located error in order, even when the first goal is very long."""
    errors = list(LEAN_ERROR.finditer(log))
    if not errors or len(log) <= 6000:
        return log[-6000:]
    headers = "\n".join(error.group() for error in errors)
    # Keep the full log on disk. Avoid reprinting headers in either excerpt.
    start = errors[0].end()
    stop = min(start + 3000, errors[1].start() if len(errors) > 1 else len(log))
    tail = max(stop, len(log) - 3000)
    return (headers + "\nFirst diagnostic context:" + log[start:stop] +
            "\nLog tail:\n" + LEAN_ERROR.sub("", log[tail:]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("epoch", choices=sorted({epoch for epoch, _ in ROOT_COUNTS}))
    cli.add_argument("stage", type=pathlib.Path)
    cli.add_argument("out", type=pathlib.Path)
    cli.add_argument("mode", choices=("prepare", "replay"))
    args = cli.parse_args()
    epoch, stage, out = args.epoch, args.stage.resolve(), args.out.resolve()
    scope = os.environ.get("STEP4_REPLAY_SCOPE", "original")
    purpose = os.environ.get("STEP4_REPLAY_PURPOSE", "stock")
    require((epoch, scope) in ROOT_COUNTS, "unsupported epoch and scope")
    require(purpose in {"stock", "independent-repeat"}, "unsupported replay purpose")

    head, tree = revision("HEAD"), revision("HEAD^{tree}")
    freeze = os.environ.get(EXPECTED_FREEZE_ENV, "")
    candidates = frozen_json(M39_HEAD, "CANDIDATES.json")
    registry = frozen_json(M39_HEAD, "CONTRACTS.json")
    lock = frozen_json(M39_HEAD, "SOURCE_LOCK.json")
    extension = frozen_json(M39_HEAD, "RESEARCH_EXTENSION_CONTRACTS.json")
    require(registry["claim"] == lock["claim"] == extension["claim"] == "RH_OPEN", "claim firewall")
    authenticate_actual_height_adapter(head)
    require(revision(f"{head}:{LITERAL_PREIMAGE_SOURCE}") == LITERAL_PREIMAGE_BLOB,
            "Round 20 literal preimage source pin differs")
    intake = frozen_json(M39_HEAD, "M15_M22_INTAKE.json")
    staged_intake = frozen_json(M39_HEAD, "M24_M26_INTAKE.json")
    added = frozen_json(M39_HEAD, "ADDED_PATHS.json")
    all_new = {p for p in added if p.endswith(".lean") and not p.startswith("verification/")} | set(RESEARCH_SOURCE_SCOPES)
    roots, fragments, targets = select_scope(candidates, extension, intake, registry, epoch, scope)
    if any(root["file"] == M15_COVERAGE_SOURCE for root in roots):
        authenticate_m15_coverage_source(head)
    expected_sources = authenticate_expected_sources(candidates["expected_type_sources"], head, freeze)
    if scope == GWIN02_SCOPE:
        require(purpose == "independent-repeat", "GWIN.02 requires a fresh independent repeat")
        fixture = expected_repo_path(expected_name(roots[0]))
        require(revision(f"{head}:{GWIN02_SOURCE}") == GWIN02_SOURCE_BLOB,
                "GWIN.02 candidate source pin differs")
        require(expected_sources[expected_name(roots[0])] == GWIN02_EXPECTED_ORIGIN
                and revision(f"{GWIN02_EXPECTED_ORIGIN}:{fixture}") ==
                revision(f"{head}:{fixture}") == GWIN02_EXPECTED_BLOB,
                "GWIN.02 expected source pin differs")
    if scope == SLACK_SCOPE:
        require(purpose == "independent-repeat", "S34S.01 requires a fresh independent repeat")
        require(revision(f"{head}:{SLACK_SOURCE}") == SLACK_SOURCE_BLOB
                and (stage / SLACK_SOURCE).read_bytes() == git("show", f"{head}:{SLACK_SOURCE}"),
                "S34S.01 candidate source pin differs")
        fixture = expected_repo_path(expected_name(roots[0]))
        require(expected_sources[expected_name(roots[0])] == SLACK_EXPECTED_ORIGIN
                and revision(f"{head}:{fixture}") == SLACK_EXPECTED_BLOB,
                "S34S.01 expected source pin differs")
    contract_successor = None
    if (epoch, scope) == ("native", "original"):
        contract_successor = frozen_json(head, "S504D_REAL_CONTRACT.json")
        roots = select_real_exponent_successor(roots, registry, contract_successor)
        legacy = contract_successor["legacy"]
        historical_freeze = expected_sources[legacy["expected_file"]]
        require(historical_freeze == legacy["expected_source"]
                and revision(f"{historical_freeze}:{expected_repo_path(legacy['expected_file'])}") ==
                legacy["expected_blob"], "S5.04d historical expected source differs")
        expected_sources[contract_successor["expected_file"]] = authenticate_research_intake(head, contract_successor)
    source_transitions = {}
    if scope in RESEARCH_INTAKES:
        record = RESEARCH_INTAKES[scope]
        expected_sources[record["expected_file"]] = authenticate_research_intake(head, record, source_transitions)
    shared_sources = authenticate_shared_sources(head, scope, source_transitions)
    retained_core = authenticate_retained_core_sources(head, epoch, scope, staged_intake)
    expected_files = sorted({expected_name(r) for r in roots})
    elaboration = replay_elaboration_profile(epoch, scope, (stage / "lakefile.toml").read_bytes())
    context = {
        "head": head, "tree": tree, "epoch": epoch, "scope": scope, "purpose": purpose,
        "expected_source_freeze": freeze,
        "expected_type_sources": {name: expected_sources[name] for name in expected_files},
        "direct_elaboration_resources": elaboration,
    }
    if contract_successor is not None:
        context["contract_successor"] = contract_successor
    if shared_sources:
        context["shared_source_blobs"] = shared_sources
    if retained_core:
        context["retained_core_source_blobs"] = retained_core
    if source_transitions:
        context["reviewed_source_transitions"] = source_transitions
    if M55_INVARIANTS in source_transitions:
        require((epoch, scope) == ("compact", M55_FULL_SCOPE), "M55 clearing outside the actual trace")
        all_new.update(M55_CLEARING)
    out.mkdir(parents=True, exist_ok=True)

    if args.mode == "prepare":
        if epoch in COMPACT_EPOCHS:
            for path in sorted(p for p in all_new if permitted_source(p, epoch, scope, staged_intake, retained_core)):
                materialize(git("show", f"{head}:{path}"), stage / path)
        else:
            stage_head = subprocess.check_output(["git", "-C", str(stage), "rev-parse", "HEAD"]).decode().strip()
            require(stage_head == head, "host stage is not the successor checkout")
        for name in expected_files:
            materialize(git("show", f"{expected_sources[name]}:{expected_repo_path(name)}"),
                        stage / expected_stage_path(name))
        compiler = lock["compact" if epoch in COMPACT_EPOCHS else "host"]
        require((stage / "lean-toolchain").read_text(encoding="utf-8").strip() == compiler["lean"], "compiler epoch")
        manifest = json.loads((stage / "lake-manifest.json").read_text(encoding="utf-8"))
        require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [compiler["mathlib"]],
                "mathlib epoch")
        verify_transition_stage(head, stage, source_transitions)
        write_json(out / "successor-inputs.json", context)
        write_json(out / "stage-inventory.json", tracked_inventory(stage))
        return

    require(json.loads((out / "successor-inputs.json").read_text(encoding="utf-8")) == context,
            "replay inputs changed after preparation")
    inventory = json.loads((out / "stage-inventory.json").read_text(encoding="utf-8"))
    require(tracked_inventory(stage) == inventory, "stage mutated before compile")
    verify_transition_stage(head, stage, source_transitions)

    def logrun(command, name):
        path = out / f"{name}.log"
        progress = name.startswith(("module-", "dependency-"))
        if progress:
            print("BUILD START", name, flush=True)
        with path.open("wb") as stream:
            run = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT, check=False)
        if progress:
            print("BUILD END", name, run.returncode, flush=True)
        if run.returncode:
            print("FAILED", name, flush=True)
            print(failure_excerpt(path.read_text(encoding="utf-8", errors="replace")), flush=True)
        return run.returncode == 0

    require(logrun(["lean", "--version"], "lean-version"), "Lean unavailable")
    finished = {}

    def compile_one(path):
        if path in finished:
            return finished[path]
        require(permitted_source(path, epoch, scope, staged_intake, retained_core), f"scope-excluded module: {path}")
        source = stage / path
        require(source.is_file(), f"missing source {path}")
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source.read_text(encoding="utf-8"), re.M)
        for imported in imports:
            dep = imported.replace(".", "/") + ".lean"
            require(permitted_source(dep, epoch, scope, staged_intake, retained_core), f"scope-excluded dependency: {dep}")
            if dep in all_new or dep.startswith("Step4PR333Expected/"):
                ok = compile_one(dep)
            elif not imported.startswith(("Mathlib", "Lean", "Std", "Init")):
                key = "@" + imported
                if key not in finished:
                    finished[key] = logrun(["lake", "build", imported], "dependency-" + imported)
                ok = finished[key]
            else:
                continue
            if not ok:
                finished[path] = False
                return False
        obj = stage / ".lake/build/lib/lean" / pathlib.Path(path).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        args = replay_module_args(path, elaboration, stage)
        finished[path] = logrun(["lake", "env", "lean", *args, "-o", str(obj), path], "module-" + module(path))
        return finished[path]

    # Repaired production modules get a dependency-authenticated compilation
    # preflight. This is diagnostic only; the complete frozen-root replay
    # and every original acceptance condition below remain mandatory.
    preflight_ok = True
    for index, repaired in enumerate(REPAIR_PREFLIGHTS.get(scope, ())):
        repair_path = "Zeta23Arithmetic/Research/Step4Compression/" + repaired
        print("REPAIR PREFLIGHT START", repair_path, flush=True)
        passed = compile_one(repair_path)
        preflight_ok = preflight_ok and passed
        receipt_name = "repair-preflight.json" if index == 0 else f"repair-preflight-{pathlib.Path(repaired).stem}.json"
        write_json(out / receipt_name, {
            **context, "module": repair_path, "blob": revision(f"{head}:{repair_path}"),
            "status": "MODULE_COMPILED" if passed else "MODULE_BUILD_FAILED",
            "proof_authority": False,
        })
        print("REPAIR PREFLIGHT END", repair_path, passed, flush=True)

    expected_status = {name: compile_one(expected_stage_path(name)) for name in expected_files}
    results = []
    for r in roots:
        name, root, source = expected_name(r), r["root"], r["file"]
        candidate_ok = compile_one(source)
        status = "BLOCKED_EXPECTED_TYPE"
        if expected_status[name]:
            status = "FAILED_CANDIDATE_BUILD"
            if candidate_ok:
                check = out / f"check-{root}.lean"
                check.write_text(
                    f"import Lean\nimport {module(expected_stage_path(name))}\nimport {module(source)}\n"
                    f"set_option pp.universes true\n#check @{root}\nexample : {r['expected']} := @{root}\n"
                    + challenge(root, r["expected"])
                    + f"set_option pp.universes false\n#print axioms {root}\n",
                    encoding="utf-8",
                )
                status = "FAILED_EXPECTED_OR_AXIOM"
                if logrun(["lake", "env", "lean", str(check)], check.stem):
                    txt = (out / f"{check.stem}.log").read_text(encoding="utf-8")
                    if txt.count(MARKER) == 1 and parse_axiom_report(root, txt) is not None:
                        status = "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL"
        results.append({
            "unit": r.get("unit_id"), "extension_id": r.get("extension_id"),
            "scope": r.get("scope"), "label": r.get("label"), "root": root, "owner": r["owner"],
            "contract_match": r["status"] == "CANDIDATE_UNCOMPILED", "status": status,
            **({"contract_version": r["contract_version"]} if "contract_version" in r else {}),
            "proof_authority": False, "expected_name": r["expected"],
            "expected_provenance": r.get("expected_provenance"),
            "expected_source_commit": expected_sources[name], "expected_build": expected_status[name],
            "candidate_build": candidate_ok, "candidate_source_blob": revision(f"{head}:{source}"),
            "exact_type_check": "PASS_PROVISIONAL" if status == "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" else "NOT_QUALIFIED",
        })

    fragment_results = []
    for r in fragments:
        root, source = r["root"], r["file"]
        status = "FAILED_FRAGMENT_MODULE"
        if compile_one(source):
            check = out / f"fragment-{root}.lean"
            check.write_text(f"import {module(source)}\n#check @{root}\n"
                             f"set_option pp.universes false\n#print axioms {root}\n", encoding="utf-8")
            status = "FAILED_FRAGMENT_AXIOM_OR_NAME"
            if logrun(["lake", "env", "lean", str(check)], check.stem) and parse_report(check, out, root) is not None:
                status = "FRAGMENT_COMPILE_AXIOM_PASS_TYPE_PENDING"
        fragment_results.append({"root": root, "status": status, "proof_authority": False})

    target_results = []
    for unit in targets:
        source = unit["target_definition_file"]
        status = "FAILED_DEFINITION_BUILD"
        if compile_one(source):
            check = out / ("definition-" + unit["unit_id"].replace(":", "_") + ".lean")
            check.write_text(f"import {module(source)}\n#check @{unit['target_definition']}\n", encoding="utf-8")
            if logrun(["lake", "env", "lean", str(check)], check.stem):
                status = "DEFINITION_ELABORATED_NOT_PROOF"
        target_results.append({"unit": unit["unit_id"], "status": status})

    require(tracked_inventory(stage) == inventory, "stage mutated after compile")
    qualification = "PROVISIONAL_REPLAY_ONLY"
    if epoch == "calibration":
        qualification = "HISTORICAL_CALIBRATION_ONLY"
    elif (scope in {"continuation-attributed", "continuation-intake-attributed"}
          or RESEARCH_INTAKES.get(scope, {}).get("attributed", False)):
        qualification = "ATTRIBUTED_RECONSTRUCTION_PROVISIONAL"
    report = {
        **context, "campaign": "STEP4_SUCCESSOR_REPLAY", "rigid_expected_type": True,
        "scope_denominator": len(roots), "definition_denominator": len(targets),
        "independence": ("FRESH_REPEAT_ONLY_NOT_INDEPENDENT_QUALIFICATION"
                         if purpose == "independent-repeat" else "STOCK_PROVISIONAL"),
        "fragments": fragment_results, "expected": expected_status, "roots": results,
        "definitions": target_results, "qualification": qualification,
        "dependency_closure": "PENDING", "alternate_kernel": "PENDING", "proof_authority": False,
    }
    write_json(out / "replay.json", report)
    units = {unit["unit_id"]: unit["owner"] for unit in targets}
    for owner in sorted({r["owner"] for r in results}):
        write_json(out / f"lane-{owner}.json", {
            **report, "owner": owner, "roots": [r for r in results if r["owner"] == owner],
            "definitions": [r for r in target_results if units[r["unit"]] == owner],
        })
    require(
        preflight_ok and all(expected_status.values())
        and all(r["status"] == "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" for r in results)
        and all(r["status"] == "DEFINITION_ELABORATED_NOT_PROOF" for r in target_results)
        and all(r["status"] == "FRAGMENT_COMPILE_AXIOM_PASS_TYPE_PENDING" for r in fragment_results),
        "replay incomplete",
    )
    if scope == GWIN02_SCOPE:
        from closure_successor import audit_gwin02

        receipt = audit_gwin02(stage, out, roots, logrun)
        require(receipt["project_declarations"] == [GWIN02_ROOT],
                "GWIN.02 depends on unexpected project declarations")
        write_json(out / "gwin02-dependency-closure.json", {
            **context, **receipt, "schema": "STEP4_GWIN02_DEPENDENCY_CLOSURE_RECEIPT_V1",
            "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "job": os.environ.get("GITHUB_JOB"), "proof_authority": False,
        })
    if scope == SLACK_SCOPE:
        from closure_successor import audit_slack_budget

        receipt = audit_slack_budget(stage, out, roots, logrun)
        write_json(out / "s34s01-dependency-closure.json", {
            **context, **receipt, "schema": "STEP4_S34S01_DEPENDENCY_CLOSURE_RECEIPT_V1",
            "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "job": os.environ.get("GITHUB_JOB"), "proof_authority": False,
        })
    if scope == "continuation-m49" and purpose == "independent-repeat":
        from closure_successor import audit_m49

        receipt = audit_m49(stage, out, roots, logrun)
        write_json(out / "m49-dependency-closure.json", {
            **context, **receipt, "schema": "STEP4_M49_DEPENDENCY_CLOSURE_RECEIPT_V1",
            "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "job": os.environ.get("GITHUB_JOB"), "proof_authority": False,
        })
    if scope == "source-joins" and purpose == "independent-repeat":
        from closure_successor import audit_native_source_joins

        receipt = audit_native_source_joins(stage, out, roots, logrun)
        write_json(out / "native-source-join-dependency-closure.json", {
            **context, **receipt, "schema": "STEP4_NATIVE_SOURCE_JOIN_DEPENDENCY_CLOSURE_RECEIPT_V1",
            "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "job": os.environ.get("GITHUB_JOB"), "proof_authority": False,
        })


if __name__ == "__main__":
    main()
