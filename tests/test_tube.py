"""Direct entry, cross-passage reuse and a two-part source prompt."""

import json

import pytest
import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(key):
    record, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(record.read_text())


def needs(key):
    return {link["atom"]: link["capability"] for link in atom(key)["requires"]}


def test_trace_the_cover_test_and_the_existing_lemma():
    record = read("B.p047-050.tube")
    occurrences = record["occurrences"]
    assert occurrences["B.p047-050.tube"]["label"] == "Definition 2.6"
    assert occurrences["B.p047-050.tube"]["pdf"] == [49, 49]
    assert occurrences["B.p051-054.tube-proof"]["pdf"] == [51, 51]
    assert occurrences["B.p067-070.tuple"]["pdf"] == [69, 69]
    assert atom("top.tube.widen.proof")["proves"] == "top.family.tube"
    assert "B.p051-054.tube" in read("top.family.tube")["appearances"]
    assert "B.p051-054.tube-proof" in read("top.tube.widen.proof")["appearances"]


def test_a_whole_book_problem_with_both_parts():
    book = read("B.x2.17")
    assert book["assignment"] == "M061"
    assert book["passage"] == "B.p051-054"
    start = book["occurrences"]["B.x2.17"]
    assert start["pdf"] == [54, 54] and start["printed"] == [54, 54]
    assert start["role"] == "prompt" and start["y"] == 102.7
    assert "B.x2.17" in read("x.top.tube.shadow")["appearances"]
    assert atom("x.top.tube.shadow.solution")["solves"] == "x.top.tube.shadow"
    used = needs("x.top.tube.shadow.solution")
    assert used["top.tube.projection.proof"] == "apply"
    assert used["top.tube.unrestricted.witness"] == "apply"


def test_skip_the_other_tasks_and_keep_choice_local():
    for key, entry in (("rail", "top.family.background"), ("miss", "top.sep.closed-set"),
                       ("shadow", "top.tube.closed-map"), ("tuple", "top.tube.coordinate")):
        required = needs("x.top.tube." + key)
        assert required[entry] == "read"
        assert not any(name.endswith((".proof", ".solution", ".witness")) for name in required)
        assert "top.tube.choice" not in required
        assert "top.family.split" not in required
    assert needs("top.tube.widen.proof")["top.family.compact"] == "apply"
    assert needs("top.tube.fip.proof")["top.sep.closed-set"] == "apply"
    assert needs("top.tube.assemble.proof")["top.tube.choice"] == "apply"
    assert needs("top.tube.projection.proof")["top.family.tube"] == "apply"
    assert needs("top.tube.unrestricted.witness")["top.family.line"] == "apply"
    assert "top.tube.choice" not in needs("top.tube.widen.proof")


@pytest.mark.parametrize("consumer, prerequisite", [
    ("top.family.tube", "top.family.background"),
    ("top.tube.assemble", "top.tube.basis"),
    ("x.top.tube.tuple.solution", "top.family.compact"),
])
def test_read_a_statement_or_solution_without_the_exercise(consumer, prerequisite):
    assert needs(consumer).get(prerequisite) == "read"


def test_public_coverage_reports_the_four_imports_and_proof_scope():
    for passage, unit, expected in (
        ("B.p047-050", "B.p047-050", {"widen": "widen", "fip": "intersectionCriterion",
                                      "assemble": "assemble"}),
        ("B.p051-054", "B.x2.17", {"projection": "projection"}),
    ):
        result = run_tool("work.py", "coverage", "--edition", "B", "--passage", passage,
                          "--unit", unit)
        assert result.returncode == 0, result.stderr + result.stdout
        report = json.loads(result.stdout)
        for key, name in expected.items():
            check = report["formal"]["checks"][f"top.tube.{key}.proof"]
            assert check["status"] == "scope-limited"
            assert check["test"] == "tests/tube.lean"
            assert check["declaration"] == f"Arche.Tube.{name}"
        if unit == "B.x2.17":
            assert report["detail"]["parts"]["shadow"]["solutions"] == ["x.top.tube.shadow.solution"]
            links = report["rows"][passage]["backlinks"]
            assert links["B.p047-050.tube"]["occurrences"] == ["B.p051-054.tube-proof"]
