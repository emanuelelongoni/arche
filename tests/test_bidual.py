"""Trace Smith's square and the independent contrasts in the public catalogue."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_smiths_square_without_attributing_the_workshops_to_him():
    square = read("cat.bidual.square.proof")
    assert square["assignment"] == "M025"
    assert square["passage"] == "S.p305-308"
    assert "S.p305-308.paths" in square["appearances"]
    foot = square["occurrences"]["S.p305-308.paths"]
    assert foot["pdf"] == [307, 307] and foot["printed"] == [289, 289]
    assert "footnote 2" in foot["label"]
    assert read("cat.bidual.independent.witness")["appearances"] == ["arche.bidual.unit.answer"]


def test_distinguish_the_source_equivalence_definition_from_the_new_journey():
    journey = read("cat.bidual.journey.proof")
    assert journey["appearances"] == ["arche.bidual.journey.answer"]
    assert journey["occurrences"]["S.p333-336.equivalence"]["label"] == "Definition 127"
    assert read("cat.bidual.transformation")["appearances"] == ["S.p317-320.transformation"]
    assert read("cat.bidual.variance-note")["passage"] == "S.p345-348"


def test_find_all_proofs_and_four_own_solutions_while_the_surveys_are_open():
    for unit, names, exercises in [
        ("S.p305-308", ["matching", "variance", "linear", "square", "invertible", "split", "forward", "slide"],
         ["unit", "challenge", "single", "rail"]),
        ("S.p317-320", ["natural"], []),
        ("S.p333-336", ["journey"], []),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "S", "--passage", unit, "--unit", unit)
        assert result.returncode == 0, result.stderr + result.stdout
        data = json.loads(result.stdout)
        for name in names:
            record = data["formal"]["checks"][f"cat.bidual.{name}.proof"]
            assert record["status"] == "scope-limited"
            assert record["test"] == "tests/bidual.lean"
        for exercise in exercises:
            maps = data["detail"]["passage_maps"].values()
            assert any(row["parts"].get(exercise, {}).get("solutions") ==
                       [f"cat.bidual.{exercise}.solution"] for row in maps)
        assert data["release"]["completed"] == 0
