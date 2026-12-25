"""Trace Smith's square and the independent contrasts in the public catalogue."""
import json

import yaml

from conftest import REPO, run_tool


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


def test_detour_statement_says_which_composite_is_the_identity():
    split = read("cat.bidual.split")["atoms"]["cat.bidual.split"]["body"]
    assert r"r\colon W\to V" in split
    assert r"r\circ f=\mathrm{id}_V" in split


def draft(part):
    path = REPO / f"library/atoms/cat-bidual/cat.bidual.{part}.yaml"
    return yaml.safe_load(path.read_text())


def test_dual_basis_and_extension_arrive_together_at_the_second_square_hint():
    challenge = draft("challenge")
    hint1, hint2 = challenge["task"]["hints"]
    supplied = {"lin.maps.extension", "cat.bidual.finite"}
    assert supplied.isdisjoint(req["atom"] for req in challenge["requires"])
    assert supplied.isdisjoint(hint1["requires"])
    assert supplied <= set(hint2["requires"]) & set(hint2["reasons"])


def test_single_dual_solution_uses_the_supplied_finite_basis_theorem():
    assert any(edge["atom"] == "cat.bidual.finite" and edge["capability"] == "apply"
               for edge in draft("single.solution")["requires"])


def test_equivalence_statement_directs_both_comparisons():
    statement = read("cat.bidual.journey")["atoms"]["cat.bidual.journey"]["body"]
    for equation in ("F = I", "G = D", "E ∶ I ⇒ GF", "E⁻¹ ∶ FG ⇒ I"):
        assert equation in statement
