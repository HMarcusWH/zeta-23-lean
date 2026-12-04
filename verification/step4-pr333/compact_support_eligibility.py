"""Select the remaining compact support proofs from the original frozen registers."""
from m36_policy import require

SCOPES = {
    "compact-support-selected": ({"s1-n2", "s2-calibration"}, 10),
    "compact-support-common": ({"common-weighted"}, 6),
    "compact-support-gamma-slack": ({"gwin", "s34slack"}, 12),
    "compact-support-arithmetic": ({"s4", "s3", "s34plus", "s34", "s4q"}, 12),
}
EXISTING_COMPACT = {"GWIN.02", "S4.Q04", "S4.Q05"}
SELECTORS = {
    "balanced-selector": "S34S.07::gamma",
    "power-selector": "I333.S34SLACK.POWER.C::gamma",
}
ROLES = {"CONDITIONAL_PROOF", "SUPPORT_PROOF"}


def selection(candidates, registry, scope):
    policy = registry["support_acceptance"]
    mandatory = set(policy["mandatory_all_units"])
    require(len(mandatory) == 111 and set(SELECTORS) == set(policy["mandatory_any_groups"])
            and all(unit in policy["mandatory_any_groups"][group] for group, unit in SELECTORS.items()),
            "frozen support acceptance or selected variants changed")
    contracts = {r["unit_id"]: r for r in registry["units"]}
    unit_ids = (mandatory | set(SELECTORS.values())) - EXISTING_COMPACT
    selected = [r for r in candidates["units"] if r["epoch"] == "compact" and r["unit_id"] in unit_ids]
    require(len(selected) == len({r["root"] for r in selected}) == len({r["unit_id"] for r in selected}) == 40,
            "compact support proof denominator")
    owners, count = SCOPES[scope]
    rows = []
    for row in selected:
        unit = contracts[row["unit_id"]]
        require(row["status"] == "CANDIDATE_UNCOMPILED" and row["proof_authority"] is False
                and row.get("replay_scope", "original") == "original" and unit["role"] in ROLES
                and unit["support_release_required"] is True and row["owner"] == unit["owner"]
                and unit["implementation_status"] == "CANDIDATE_SOURCE_WRITTEN_UNCOMPILED",
                "unexpected compact proof role or disposition: " + row["unit_id"])
        if row["owner"] in owners:
            rows.append(row)
    require(len(rows) == count, "compact support shard denominator")
    return rows
