"""Use the frozen rigid-type challenge with the stock Lean logging API."""

from intake_gate import challenge as inherited_challenge


MARKER = "STEP4_M27_EXACT_TYPE_PASS"
LEGACY_MARKER = f'  liftIO <| IO.println "{MARKER}"'


def challenge(root, expected):
    source = inherited_challenge(root, expected)
    if source.count(LEGACY_MARKER) != 1:
        raise ValueError("unexpected inherited rigid challenge marker")
    return source.replace(LEGACY_MARKER, f'  Lean.logInfo "{MARKER}"')
