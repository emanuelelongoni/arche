"""Trace from the printed proof to the independently supplied steps and back."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_separate_the_printed_argument_from_its_consequence_and_the_shrinking_return():
    record = read("B.p047-050.finite-cover")
    assert record["unit"] == "B.p047-050.separation"
    assert record["occurrences"]["B.p047-050.finite-cover"]["pdf"] == [49, 49]
    assert record["successors"]["compact.proof"] == "top.sep.compact.proof"
    assert read("top.sep.compact.proof")["appearances"] == [
        "B.p047-050.finite-cover", "arche.sep.compact.answer"
    ]
    assert read("top.sep.closed.proof")["appearances"] == ["arche.sep.compact.answer"]
    assert read("top.sep.sensor.proof")["appearances"] == ["arche.sep.sensor.answer"]
    assert read("top.family.shrink")["successors"]["shrink"] == "top.family.shrink"


def test_pair_conventions_and_the_five_encounters_remain_navigable():
    record = read("top.sep.pairs")
    assert record["appearances"][:3] == [
        "B.p047-050.separation", "B.p055-058.pairs", "B.p055-058.disjoint"
    ]
    assert record["occurrences"]["B.p022-025.cofinite"]["printed"] == [21, 21]
    assert read("top.sep.cofinite.witness")["appearances"] == ["arche.sep.alarms.answer"]
    result = run_tool("work.py", "coverage", "--edition", "B", "--unit", "B.p047-050")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["B.p047-050.separation"]["parts"]
    for part in ["alarms", "shrink", "cover", "zones", "sensor"]:
        assert parts[part]["solutions"] == [f"x.top.sep.{part}.solution"]
