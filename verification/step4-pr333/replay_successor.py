"""Replay the preserved Step 4 scopes at one successor head, provisionally."""

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess

from intake_gate import permitted as intake_permitted
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require
from m37_policy import check_lexical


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
     'source_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean': '1cf040ed91c94d3937b1307ce41122bf772208a6'},
     'roots': {'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_signed_selector_candidate': ('Step4PR333Expected.M51M50Handoff.Signed',
                                                                                                         'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_restricted_selector_candidate': ('Step4PR333Expected.M51M50Handoff.Restricted',
                                                                                                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean'),
               'Zeta23Arithmetic.Research.Step4Compression.Continuation.m51_schedule_candidate': ('Step4PR333Expected.M51M50Handoff.Schedule',
                                                                                                  'Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean')},
     'retained_core_blobs': {'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean': 'de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean': 'e63a9588937e726ca6b1839ded81d8dca5efd89f',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean': '42757bcd5045f9200772d9dc4b9e675d480b2bd0',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean': '87984918e3d2f1080b39ded1615367fc1a4f4d36',
                             'Zeta23Arithmetic/Research/Step4Compression/Continuation/M26UniformRebase.lean': '45f3e4d58249897874cc4c373b4dee928d8efac6'}},
    'continuation-m51-polar-attributed': {'owner': 'M51-POLAR',
     'attributed': True,
     'expected_file': 'M51PolarExpected',
     'expected_freeze': '3f41ed3462fd635cd9bb7e1a93598c4d51269d9e',
     'expected_parent': 'a54d7a332a635546f1c7dc3102cc031fc14ce5a3',
     'expected_blob': '2e72051fe875785f7ee8f8c5769fa71b432ccffc',
     'expected_provenance': 'M51_SECTIONS_2_4_AND_ORIGINAL_GWIN06_EXPECTED_STATEMENT',
     'source_blobs': {'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean': 'd1e2dbec6a94f9a41631a21de43517b826def0ce'},
     'roots': {'Zeta23.Step4Compression.Analytic.GWIN.m51_fixed_polar_moments': ('Step4PR333Expected.M51Polar.CommonRadius',
                                                                                 'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean'),
               'Zeta23.Step4Compression.Analytic.GWIN.m51_linear_window_of_polar': ('Step4PR333Expected.M51Polar.LinearWindow',
                                                                                    'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean'),
               'Zeta23.Step4Compression.Analytic.GWIN.m51_original_signed_window': ('Step4PR333Expected.M51Polar.GWIN06',
                                                                                    'Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean')}},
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
                "481ca86d594d4aaa87e1bff5b5c61d74ba311e1e",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean":
                "de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "e63a9588937e726ca6b1839ded81d8dca5efd89f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean":
                "42757bcd5045f9200772d9dc4b9e675d480b2bd0",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Downstream.lean":
                "4a5bebeff81ae0843049dfce6aefce1f57b40d57",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26Population.lean":
                "a0d64f9b6dfb2726cace7a94660363ce6274d360",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean":
                "87984918e3d2f1080b39ded1615367fc1a4f4d36",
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
                "daf52744d9d2b19d2b05f50502f82c368ecff72f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean":
                "0ec07d7539663fcd8cb77249ae30edf42b6bfa38",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean":
                "2153d07d724865193fb3ce8de36f7ef76a42e705",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26RebaseDefinitions.lean":
                "de4f0ceb7ea5925b661b35ee8dfcb0d116c335a2",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "e63a9588937e726ca6b1839ded81d8dca5efd89f",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25SchurPrice.lean":
                "42757bcd5045f9200772d9dc4b9e675d480b2bd0",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M26StrongResidual.lean":
                "87984918e3d2f1080b39ded1615367fc1a4f4d36",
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
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_selector_at_of_restricted":
                ("Step4PR333Expected.M50TaggedSelector.SelectorAtOfRestricted",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_schedule_of_restricted":
                ("Step4PR333Expected.M50TaggedSelector.ScheduleOfRestricted",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.m50_schedule_of_all_wide":
                ("Step4PR333Expected.M50TaggedSelector.ScheduleOfAllWide",
                 "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelector.lean"),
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
                "87984918e3d2f1080b39ded1615367fc1a4f4d36",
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
                "e490688e8d6bb29a7ebfe72acadeda60ef8bcbce",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean":
                "6fe406387dcaf588c949cab344014a7691e890df",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefix.lean":
                "a1b1e85cf6615de9d09fe107b3e7c416fd937d57",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48StrongPrefixData.lean":
                "f52bf87e21a24b5220fd5a7c83a6f64f6d5fc35b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean":
                "ce9b1ee430570979bb1613b634e5b3ab20cd562b",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean":
                "21093f59bfc23150787c8129706bd3d9e1c4ebfe",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedReceiptData.lean":
                "6ab455b66526c0cb1e0d3be0611a65cc3400a9dc",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "e63a9588937e726ca6b1839ded81d8dca5efd89f",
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
        "expected_provenance": "M49_ARCHIVE_HEIGHT_CONDITIONAL_SEPARATELY_STATED",
        "source_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean":
                "6713f61d99ab47642b58bf5c770d6bd0b7326816",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean":
                "7107a8de2aae095721322a32944ac7c5ed6a340d",
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean":
                "7aa78abecfcb15209a420aa51543377c8ac3a76b",
        },
        "retained_core_blobs": {
            "Zeta23Arithmetic/Research/Step4Compression/Continuation/M25ScalePrice.lean":
                "e63a9588937e726ca6b1839ded81d8dca5efd89f",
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
    "continuation-m51-m50-handoff-attributed": (
        "Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearBudgets.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51PolarWindow.lean",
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
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50RestrictedSelectorData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50ScalarCore.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRates.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50TaggedRatesData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebase.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M50WideRebaseData.lean",
    ),
    "continuation-m51-polar-attributed": (
        "Zeta23/Step4Compression/Analytic/GWIN/M51GammaCore.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearBudgets.lean",
        "Zeta23/Step4Compression/Analytic/GWIN/M51LinearWindow.lean",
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
    "continuation-m48-m49-tagged-handoff": (
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasis.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M48TaggedBasisData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49Budget.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletion.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean",
        "Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightReceipts.lean",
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
    ("compact", "continuation-m51-polar-attributed"): 3,
    ("compact", "continuation-m50-population-attributed"): 5,
    ("compact", "continuation-m50-tagged-selector-attributed"): 15,
    ("compact", "continuation-m50-wide-rebase-attributed"): 5,
    ("generic", "continuation-m42-frame"): 1,
    ("generic", "continuation-m42-m47-trace"): 6,
    ("generic", "continuation-m55-finite-class-count"): 1,
    ("compact", "continuation-m42-normalized-trace-attributed"): 1,
    ("generic", "continuation-m49"): 2,
    ("compact", "continuation-m49-fixed-height"): 16,
    ("compact", "continuation-m48-m49-tagged-handoff"): 14,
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
    return subprocess.check_output(["git", "-C", str(REPO), *args])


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

    for name, freeze in sources.items():
        path = expected_repo_path(name)
        require(revision(f"{head}:{path}") == revision(f"{freeze}:{path}"), f"unexpected expected-source blob for {name}")
    return sources


def authenticate_research_intake(head, record):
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
    require(revision(f"{freeze}:{path}") == revision(f"{head}:{path}") == record["expected_blob"],
            f"{owner} expected-source blob differs")
    for source, blob in record["source_blobs"].items():
        require(revision(f"{head}:{source}") == blob, f"{owner} candidate source differs: {source}")
    return freeze


def authenticate_retained_core_sources(head, epoch, scope, staged_intake):
    pins = RESEARCH_INTAKES.get(scope, {}).get("retained_core_blobs", {})
    require(not pins or epoch == "compact", "Retained core sources require the compact epoch")
    retained = {}
    eligible = set(staged_intake["candidate_modules"]) | set(staged_intake["definition_modules"])
    for path, current_blob in sorted(pins.items()):
        require(path in eligible
                and path not in staged_intake["attributed_modules"]
                and path not in RESEARCH_SOURCE_SCOPES, f"Not a retained non-attributed core source: {path}")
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
    """Apply the finite resource settings from the exact Lake configuration."""
    require(epoch in COMPACT_EPOCHS or epoch in {"generic", "native"}, "unknown compiler epoch")
    profile = "compact" if epoch in COMPACT_EPOCHS else "host"
    digest = hashlib.sha256(lakefile).hexdigest()
    require(digest == REPLAY_LAKEFILE_SHA256[profile], f"unexpected replay Lake configuration for {profile}")
    stack = ["--tstack=400000"] if profile == "compact" else []
    package = [*stack, "-DmaxHeartbeats=800000"]
    arithmetic = [*stack, "-DmaxHeartbeats=4000000"] if profile == "compact" else package
    return {"lakefile_sha256": digest, "package": package, "arithmetic": arithmetic}


def direct_elaboration_args(path, profile):
    # Standalone expected fixtures receive the package budget.
    arithmetic = path == "Zeta23Arithmetic.lean" or path.startswith("Zeta23Arithmetic/")
    return profile["arithmetic"] if arithmetic else profile["package"]


def tracked_inventory(stage):
    return {
        p.relative_to(stage).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in stage.rglob("*.lean")
        if ".lake" not in p.relative_to(stage).parts
    }


def permitted_source(path, epoch, scope, staged_intake, retained_core=()):
    retained = (epoch == "compact" and path in retained_core
                and path in RESEARCH_INTAKES.get(scope, {}).get("retained_core_blobs", {})
                and path not in staged_intake["attributed_modules"])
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


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def parse_report(check, out, root):
    return parse_axiom_report(root, (out / f"{check.stem}.log").read_text(encoding="utf-8"))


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
    intake = frozen_json(M39_HEAD, "M15_M22_INTAKE.json")
    staged_intake = frozen_json(M39_HEAD, "M24_M26_INTAKE.json")
    added = frozen_json(M39_HEAD, "ADDED_PATHS.json")
    all_new = {p for p in added if p.endswith(".lean") and not p.startswith("verification/")} | set(RESEARCH_SOURCE_SCOPES)
    roots, fragments, targets = select_scope(candidates, extension, intake, registry, epoch, scope)
    expected_sources = authenticate_expected_sources(candidates["expected_type_sources"], head, freeze)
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
    if scope in RESEARCH_INTAKES:
        record = RESEARCH_INTAKES[scope]
        expected_sources[record["expected_file"]] = authenticate_research_intake(head, record)
    shared_sources = {}
    for path in RESEARCH_SHARED_SOURCES.get(scope, ()):
        provider = RESEARCH_INTAKES[RESEARCH_SOURCE_SCOPES[path]]
        authenticate_research_intake(head, provider)
        shared_sources[path] = provider["source_blobs"][path]
    retained_core = authenticate_retained_core_sources(head, epoch, scope, staged_intake)
    expected_files = sorted({expected_name(r) for r in roots})
    elaboration = direct_elaboration_profile(epoch, (stage / "lakefile.toml").read_bytes())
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
        write_json(out / "successor-inputs.json", context)
        write_json(out / "stage-inventory.json", tracked_inventory(stage))
        return

    require(json.loads((out / "successor-inputs.json").read_text(encoding="utf-8")) == context,
            "replay inputs changed after preparation")
    inventory = json.loads((out / "stage-inventory.json").read_text(encoding="utf-8"))
    require(tracked_inventory(stage) == inventory, "stage mutated before compile")

    def logrun(command, name):
        path = out / f"{name}.log"
        with path.open("wb") as stream:
            run = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT, check=False)
        if run.returncode:
            print("FAILED", name, path.read_text(encoding="utf-8", errors="replace")[-6000:], flush=True)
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
        args = direct_elaboration_args(path, elaboration)
        finished[path] = logrun(["lake", "env", "lean", *args, "-o", str(obj), path], "module-" + module(path))
        return finished[path]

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
        all(expected_status.values())
        and all(r["status"] == "STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" for r in results)
        and all(r["status"] == "DEFINITION_ELABORATED_NOT_PROOF" for r in target_results)
        and all(r["status"] == "FRAGMENT_COMPILE_AXIOM_PASS_TYPE_PENDING" for r in fragment_results),
        "replay incomplete",
    )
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
