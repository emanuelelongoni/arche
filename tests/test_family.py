"""Print and PDF disagree by one here. Keep the two continuity tests distinct."""
import json

from conftest import run_tool


def read(tool, *args):
    result = run_tool(tool, *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_shrink_and_the_tube_to_the_right_consumers():
    record = read("source.py", "top.family.evaluate.proof")
    assert record["unit"] == "B.p102-105.family"
    assert record["appearances"] == ["B.p102-105.evaluate"]
    proof = record["occurrences"]["B.p102-105.evaluate"]
    assert (proof["pdf"], proof["printed"], proof["y"]) == ([105, 105], [106, 106], 248.4)
    for target, premise, absent in [
        ("evaluate", "shrink", "tube"), ("split", "tube", "shrink")
    ]:
        use = record["occurrences"][f"B.p102-105.{target}"]
        assert {f"{target}.proof", premise} <= set(use["parts"])
        assert absent not in use["parts"]
        assert record["atoms"][f"top.family.{target}.proof"]["kind"] == "proof"


def test_the_sensor_is_original_practice_and_does_not_close_exercise_5_3():
    witness = read("source.py", "top.family.pointwise.witness")
    source = witness["occurrences"][witness["appearances"][0]]
    assert source["role"] == "independent-solution"
    assert witness["atoms"]["top.family.pointwise.witness"]["kind"] == "witness"
    result = read("work.py", "coverage", "--edition", "B", "--unit", "B.p102-105")
    practice = result["detail"]["passage_maps"]["B.p102-105.family"]["parts"]
    for part in ["sensor", "rectangle", "transfer"]:
        assert practice[part]["solutions"] == [f"x.top.family.{part}.solution"]
    assert witness["unit"] == "B.p102-105.family"
    assert "B.x5.3" not in witness["occurrences"]


def test_public_report_records_the_six_imports_with_their_scopes():
    report = read("work.py", "coverage", "--edition", "B", "--unit", "B.p102-105")
    for result in ["evaluate", "split", "join", "test", "reverse", "detect"]:
        check = report["formal"]["checks"][f"top.family.{result}.proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/family.lean"


def test_pointwise_and_compact_open_trials_share_the_local_rules():
    local = read("source.py", "top.family.at-point")
    assert set(local["appearances"]) == {"arche.family.ratio", "arche.family.return"}
    rules = local["atoms"]["top.family.at-point"]
    assert rules["kind"] == "statement"
    assert "neighbourhood" in rules["body"]
    for key, part in [("arche.family.ratio", "pointwise.witness"),
                      ("arche.family.return", "detect.proof")]:
        assert {part, "at-point"} <= set(local["occurrences"][key]["parts"])
