"""Public trace from an original comparison back to its two printed questions."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_separate_the_identity_direction_from_the_pointwise_obstruction():
    row = read("top.exponential.identity.proof")
    assert row["appearances"] == ["B.p098-101.identity"]
    result = row["occurrences"]["B.p098-101.identity"]
    assert (result["pdf"], result["printed"]) == ([101, 102], [102, 103])
    assert row["atoms"]["top.exponential.identity.proof"]["kind"] == "proof"
    failure = read("top.exponential.pointwise.witness")
    assert failure["appearances"] == ["arche.wire.swap"]
    assert failure["occurrences"]["arche.wire.swap"]["role"] == "independent-solution"


def test_follow_the_adjunction_definition_to_both_changes_and_original_practice():
    row = read("top.exponential.natural.proof")
    source = row["occurrences"]["B.p090-093.adjunction"]
    assert (source["pdf"], source["printed"], source["y"]) == ([91, 91], [92, 92], 151.8)
    assert row["appearances"] == ["arche.wire.compatibility"]
    assert row["successors"]["natural"] == "top.exponential.natural"
    result = run_tool("work.py", "coverage", "--edition", "B", "--unit", "B.p090-093")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    parts = report["detail"]["passage_maps"]["B.p090-093.adjunction"]["parts"]
    for part in ["assembly", "display"]:
        assert parts[part]["solutions"] == [f"x.top.exponential.{part}.solution"]
