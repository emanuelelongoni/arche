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


def test_public_imports_check_four_different_arguments():
    for block, proofs in [
        ("A.p302-305", {"binary": "binaryCheck"}),
        ("A.p310-313", {"test": "testPrime", "top": "topTerm", "success": "firstCheck"}),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "A", "--passage", block)
        assert result.returncode == 0, result.stderr + result.stdout
        report = json.loads(result.stdout)
        for part, decl in proofs.items():
            entry = report["formal"]["checks"]["ring.reduction." + part + ".proof"]
            assert entry["status"] == "scope-limited"
            assert entry["declaration"] == "Arche.Reduction." + decl
            assert entry["test"] == "tests/reduction.lean"
        assert report["release"]["completed"] == 0


def test_a_fresh_attempt_does_not_depend_on_any_answer():
    from conftest import REPO
    import yaml

    def needs(atom):
        record = REPO / f"library/atoms/ring-reduction/{atom}.yaml"
        return {edge["atom"]: edge["capability"] for edge in yaml.safe_load(record.read_text())["requires"]}

    for tag in ["three", "repair"]:
        prompt = needs("x.ring.reduction." + tag)
        assert not any(key.startswith("ring.reduction.") for key in prompt)
        assert prompt["ring.forced.reduction"] == "read"
        for level in ["1", "2"]:
            hint = needs("ring.reduction." + tag + "-hint" + level)
            assert hint["x.ring.reduction." + tag] == "read"
            assert hint["ring.forced.reduction"] == "apply"
        answer = needs("x.ring.reduction." + tag + ".solution")
        assert answer["ring.content.gcd"] == "apply"
        assert answer["ring.reduction.binary.proof"] == "apply"
    assert needs("ring.reduction.top")["ring.content.criteria"] == "read"
    assert needs("ring.reduction.top.proof")["ring.content.prime-divisor"] == "apply"
    direct = needs("ring.reduction.test.proof")
    for capability in ["polynomials", "maps", "units", "criteria", "gcd"]:
        assert direct["ring.content." + capability] == "apply"
    assert "ring.content.transfer" not in direct and "ring.content.gauss" not in direct
    assert needs("ring.reduction.binary.proof")["ring.reduction.quadratic"] == "apply"


def test_roots_and_the_binary_example_are_both_in_the_opening_subsection():
    info = read("ring.reduction.root")
    occurrence, = info["appearances"]
    intro = info["occurrences"][occurrence]
    assert (intro["section"], intro["pdf"], intro["printed"], intro["y"]) == (
        "V.5.1", [304, 304], [281, 281], 91.2
    )
    assert info["occurrences"]["A.p302-305.binary"]["section"] == intro["section"]
