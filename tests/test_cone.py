"""Check public provenance and prerequisites for the two-term reading."""
import json

import yaml
from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_cochain_grading_and_distinct_origins_of_the_two_squares():
    source = read("mod.cone.chase")
    assert source["assignment"] == "M057"
    assert source["passage"] == "A.p626-629"
    for label, page, y, part in [
        ("Cochain convention", 614, 462.7, "grading"),
        ("Shift", 619, 103.4, "shift"),
        ("Cone construction", 629, 158.2, "arrows"),
        ("Proposition 4.1", 629, 530.5, "chase"),
        ("Definition 4.3", 630, 541.7, "quasi"),
        ("Example 4.6", 631, 415.8, "weak"),
        ("Definition 4.9", 635, 318.0, "inverse"),
    ]:
        row, = (r for r in source["occurrences"].values() if r.get("label") == label)
        assert row["role"] == "passage" and part in row["parts"]
        assert (row["pdf"][0], row["printed"][0], row["y"]) == (page, page - 23, y)
    assert "A.xIX.4.1" in source["gaps"]["survey"]
    for task in ["fold", "undo"]:
        for suffix, role in [("", "original-practice"), (".solution", "independent-solution")]:
            result = read("x.mod.cone." + task + suffix)
            occurrence, = result["appearances"]
            assert result["occurrences"][occurrence]["role"] == role


def needs(key):
    path = REPO / f"library/atoms/cone/{key}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(path.read_text())["requires"]}


def test_positive_sign_and_two_failed_converses_are_never_prerequisites():
    for key in ["mod.cone.positive", "mod.cone.strict", "mod.cone.weak"]:
        data = read(key)["atoms"]
        witness = key + ".witness"
        assert data[key]["refuted_by"] == [witness]
        assert data[witness]["refutes"] == key
        for atom in data:
            assert key not in needs(atom)


def test_none_of_the_entry_routes_require_the_answers():
    for k in ["cancel", "maps", "row", "chase", "parity", "detect", "implications", "return"]:
        inputs = needs("mod.cone." + k)
        assert inputs["mod.cone.grading"] == "read"
        assert inputs["mod.balance.linear"] == "read"
        assert not any(key.endswith((".proof", ".solution", ".witness")) for key in inputs)
    for task in ["fold", "undo"]:
        prompt = "x.mod.cone." + task
        for k in [prompt, "mod.cone." + task + "-hint1", "mod.cone." + task + "-hint2"]:
            inputs = needs(k)
            assert not any(key.endswith((".proof", ".solution", ".witness")) for key in inputs)
            if k == prompt:
                for key in ["mod.cone.quasi", "mod.balance.homology", "mod.cone.grading"]:
                    assert inputs[key] == "read"
            else:
                assert inputs[prompt] == "read"
                assert inputs["mod.cone.grading"] == "apply"
            if task == "fold":
                assert not ({"mod.cone.shift", "mod.cone.arrows"} & inputs.keys())
            else:
                assert "mod.cone.square" not in inputs
    assert needs("mod.cone.fold-hint2")["mod.cone.connecting"] == "apply"
    assert needs("mod.cone.undo-hint2")["mod.cone.inverse"] == "apply"


def test_reading_a_proof_alone_or_returning_without_the_practice():
    for part in ["cancel", "maps", "row", "chase", "parity", "detect", "implications", "return"]:
        inputs = needs("mod.cone." + part + ".proof")
        assert inputs["mod.balance.linear"] == "apply"
        assert inputs["mod.cone.grading"] == "apply"
        if part in {"cancel", "maps", "row", "chase", "parity", "detect"}:
            assert inputs["mod.cone.arrows"] == "apply"
            assert inputs["mod.cone.shift"] == "apply"
        if part in {"chase", "detect", "parity", "implications", "return"}:
            assert inputs["mod.balance.homology"] == "apply"
            assert inputs["grp.cosets.quotient-group"] == "apply"
    assert needs("mod.cone.weak.witness")["mod.tor.row.proof"] == "apply"
    assert needs("mod.cone.positive.witness")["mod.cone.maps.proof"] == "apply"
    for task in ["fold", "undo"]:
        inputs = needs("x.mod.cone." + task + ".solution")
        assert inputs["x.mod.cone." + task] == "read"
        assert inputs["mod.balance.homology"] == "apply"
        assert inputs["mod.cone.quasi"] == "apply"
        if task == "fold":
            assert inputs["mod.cone.chase.proof"] == "apply"
            assert inputs["mod.cone.positive.witness"] == "apply"
        else:
            assert not ({"mod.cone.detect.proof", "mod.cone.chase.proof"} & inputs.keys())
            assert inputs["mod.cone.strict.witness"] == "apply"
            assert inputs["mod.cone.weak.witness"] == "apply"
    assert needs("mod.cone.return.proof")["mod.cone.detect.proof"] == "apply"
    assert needs("mod.cone.return.proof")["mod.cone.implications.proof"] == "apply"


def test_coverage_retains_two_whole_problems_and_the_scope_of_each_import():
    report = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.p626-629")
    assert report.returncode == 0, report.stderr + report.stdout
    result = json.loads(report.stdout)
    parts = result["detail"]["passage_maps"]["A.p626-629.cone"]["parts"]
    for task in ["fold", "undo"]:
        assert parts[task]["solutions"] == ["x.mod.cone." + task + ".solution"]
    for part, decl in [
        ("cancel", "cancel"), ("maps", "fold"), ("row", "row"), ("chase", "lift"),
        ("parity", "parity"), ("detect", "connect"),
        ("implications", "implications"), ("return", "noInverse"),
    ]:
        check = result["formal"]["checks"]["mod.cone." + part + ".proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/cone.lean"
        assert check["declaration"] == "Arche.Cone." + decl
    assert result["release"]["completed"] == 0
