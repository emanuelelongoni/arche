"""A V. Separate the source argument from the added exercise and repair."""

import json
from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_one_page_distinguishes_the_test_its_argument_and_the_counterexample():
    result = read("ring.reduction.test.proof")
    assert result["assignment"] == "M052"
    for part, y in [("test", 448.4), ("test.proof", 498.4), ("degree.witness", 548.5)]:
        row, = [r for r in result["occurrences"].values() if part in r["parts"]]
        assert row["pdf"] == [310, 310] and row["printed"] == [287, 287]
        assert row["y"] == y and row["role"] == "passage"
        assert result["successors"][part] == "ring.reduction." + part
    binary = read("ring.reduction.binary.proof")
    assert binary["occurrences"]["A.p302-305.binary"]["y"] == 347.6


def test_practice_keeps_the_converse_separate_from_the_source_warning():
    for part in ["three", "repair"]:
        problem = read("x.ring.reduction." + part)
        question, = problem["appearances"]
        assert problem["occurrences"][question]["role"] == "original-practice"
        solution = read("x.ring.reduction." + part + ".solution")
        answer, = solution["appearances"]
        assert solution["occurrences"][answer]["role"] == "independent-solution"
        assert "pdf" not in solution["occurrences"][answer]
    assert "converse.witness" in solution["occurrences"][answer]["parts"]
    result = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.p310-313")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["A.p310-313.reduction"]["parts"]
    for part in ["three", "repair"]:
        assert parts[part]["solutions"] == ["x.ring.reduction." + part + ".solution"]
