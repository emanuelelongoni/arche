"""Roman I 13–15 through the public catalogue and source reports."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def needs(atom):
    record = REPO / f"library/atoms/singular/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_new_tensor_uses_the_dual_but_an_attempt_needs_only_real_arithmetic():
    record = read("source.py", "lin.singular.tensor.proof")
    assert record["assignment"] == "M036"
    assert record["appearances"] == ["arche.singular.tensor"]
    assert record["occurrences"]["arche.singular.tensor"]["role"] == "independent-solution"
    located = record["occurrences"]["L.p425-428.tensor"]
    assert (located["pdf"], located["printed"], located["y"]) == ([425, 425], [424, 424], 465.3)
    element = record["occurrences"]["L.p425-428.simple"]
    assert (element["pdf"], element["printed"], element["y"]) == ([426, 426], [425, 425], 195.3)
    for consumer in ("lin.singular.tensor", "lin.singular.tensor.proof", "x.lin.singular.meter.solution"):
        deps = needs(consumer)
        assert "lin.maps.functional" in deps and "cat.bidual.dual" in deps
        assert "lin.singular.evaluate" in deps
    for consumer in ("x.lin.singular.meter", "lin.singular.meter-hint1", "lin.singular.meter-hint2"):
        deps = needs(consumer)
        assert "lin.singular.dots" in deps
        assert not ({"cat.bidual.dual", "lin.singular.evaluate", "lin.singular.svd"} & deps.keys())


def test_choices_and_obstructions_keep_distinct_prerequisites_and_locations():
    svd = read("source.py", "lin.singular.svd")
    assert svd["appearances"] == ["L.p417-420.svd"]
    assert svd["occurrences"]["L.p417-420.singular"]["y"] == 331.3
    assert svd["occurrences"]["L.p417-420.svd"]["pdf"] == [418, 418]
    for part in ("bases", "bases.solution", "bases-hint1", "bases-hint2",
                 "choices", "choices.proof", "classify", "classify.proof", "fixed.witness"):
        deps = needs(("x." if part in ("bases", "bases.solution") else "") + "lin.singular." + part)
        assert "lin.singular.svd" in deps and "lin.singular.panel" in deps
        assert "lin.singular.evaluate" not in deps
    assert "lin.pivot.product" in needs("lin.singular.bases-hint2")
    assert "lin.singular.frame" in needs("lin.singular.classify.proof")
    assert "lin.singular.response" not in needs("x.lin.singular.bases")
    module = read("source.py", "lin.singular.module")
    assert module["occurrences"]["L.p429-432.grid"]["y"] == 608.5
    for part in ("grid", "grid.solution", "grid-hint1", "grid-hint2",
                 "integer", "integer.proof", "normalise", "normalise.witness"):
        deps = needs(("x." if part in ("grid", "grid.solution") else "") + "lin.singular." + part)
        assert "lin.singular.module" in deps
        assert "lin.singular.svd" not in deps
    for key in ("meter", "bases", "grid"):
        for level in (1, 2):
            assert needs(f"lin.singular.{key}-hint{level}")[f"x.lin.singular.{key}"] == "read"


def test_only_the_named_proof_imports_supply_formal_evidence():
    for passage, expected in (
        ("L.p417-420", {"response": "signal", "line": "oneLine",
                        "choices": "complete", "classify": "forced"}),
        ("L.p425-428", {"tensor": "recover"}),
        ("L.p429-432", {"integer": "integer", "repairs": "repairs"}),
    ):
        report = read("work.py", "coverage", "--edition", "L", "--passage", passage)
        for part, declaration in expected.items():
            entry = report["formal"]["checks"][f"lin.singular.{part}.proof"]
            assert entry["status"] == "scope-limited"
            assert entry["test"] == "tests/singular.lean"
            assert entry["declaration"] == "Arche.Singular." + declaration
        assert report["release"]["completed"] == 0


def test_the_frobenius_problem_belongs_to_the_first_block_after_the_page_break():
    units = read("work.py", "inventory", "--all")["units"]
    task = units["L.x13.6"]
    assert (task["passage"], task["page"], task["through"]) == ("L.p417-420", 420, 421)
    assert "L.x13.6" in units["L.p421-424"]["continuations"]
