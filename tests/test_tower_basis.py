"""Trace Roman IV's field tower from the public study catalogue."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_two_tests_and_the_restricted_degree_count():
    report = read("F.p017-020.tower")
    assert report["assignment"] == "M042"
    assert report["occurrences"]["F.p017-020.product"]["pdf"] == [18, 18]
    assert report["occurrences"]["F.p017-020.product"]["printed"] == [19, 19]
    for part in ["independent", "spanning", "degree"]:
        proof = report["successors"][part + ".proof"]
        assert report["atoms"][proof]["kind"] == "proof"
        assert "F.p017-020." + part in read(proof)["appearances"]
    assert report["occurrences"]["arche.tower.message"]["role"] == "original-practice"
    assert report["successors"]["message.solution"] == "x.fld.tower.message.solution"


def test_distinguish_the_finite_count_from_the_infinite_base_witness():
    letters = read("fld.tower.count")
    assert letters["occurrences"]["F.p204-207.letters"]["pdf"] == [204, 204]
    assert letters["occurrences"]["arche.tower.message.answer"]["role"] == "independent-solution"
    for part in ["relay", "proposal"]:
        proof = read(f"x.fld.tower.{part}.solution")
        assert proof["appearances"] == [f"arche.tower.{part}.answer"]
    failure = read("fld.tower.converse.witness")
    assert failure["atoms"]["fld.tower.converse"]["kind"] == "refuted-claim"
    assert failure["appearances"] == ["arche.tower.proposal.answer"]
    assert failure["occurrences"]["F.p029-032.simple"]["printed"] == [31, 31]


def test_proposal_requires_only_the_notation_and_the_fields_before_the_verdict():
    report = read("arche.tower.proposal")
    parts = report["successors"]

    def published(part):
        path, = (REPO / "library/atoms").glob(f"*/{parts[part]}.yaml")
        return yaml.safe_load(path.read_text())

    task = published("proposal")
    assert {(edge["atom"], edge["capability"]) for edge in task["requires"]} == {
        ("fld.tower.degree-notation", "read"), ("fld.tower.pair", "read")
    }
    assert {"proposal", "converse"} <= set(report["occurrences"]["arche.tower.proposal"]["parts"])
    assert published("converse.witness")["refutes"] == parts["converse"]


def test_find_all_eight_imports_with_their_owning_passage():
    report = run_tool("work.py", "coverage", "--edition", "F", "--passage", "F.p017-020")
    assert report.returncode == 0, report.stderr
    data = json.loads(report.stdout)
    assert data["practice"]["missing"] == 0
    for part, declaration in [
        ("regroup", "regroup"), ("independent", "testZero"), ("spanning", "spanning"),
        ("product", "product"), ("degree", "degrees"), ("count", "countMessages"),
        ("obstruction", "obstruction"), ("quadratic", "quadratic"),
    ]:
        proof = data["formal"]["checks"][f"fld.tower.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.TowerBasis.{declaration}"
        assert proof["test"] == "tests/tower_basis.lean"
