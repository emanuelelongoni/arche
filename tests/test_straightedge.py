"""Public entry points for the construction problem and Aluffi's supporting exercise."""

import json
import re

import yaml

from conftest import REPO, run_tool


def read(*args):
    report = run_tool(*args)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def needs(atom):
    record = REPO / f"library/atoms/straightedge/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_three_calculations_feed_the_forward_geometric_step():
    result = read("source.py", "x.fld.draw.ink")
    prompt = result["occurrences"]["A.xVII.3.5"]
    assert prompt["role"] == "prompt" and prompt["label"] == "3.5"
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([450, 450], [427, 427], 509.9)
    assert len(prompt["parts"]) == 4
    for part in ["join", "swing", "cross"]:
        atom = "fld.draw." + part
        assert needs(atom + ".proof")["fld.draw.plane"] == "read"
        assert needs("x.fld.draw.ink.solution")[atom] == "apply"
        assert atom not in needs("x.fld.draw.ink")
        assert atom not in needs("fld.draw.ink-hint1")
        assert atom not in needs("fld.draw.ink-hint2")
    assert result["occurrences"]["arche.draw.ink.answer"]["role"] == "independent-solution"


def test_tower_criterion_and_cube_order_use_different_evidence():
    route = read("source.py", "fld.draw.criterion")
    assert route["unit"] == "A.p448-451.orders"
    item = route["occurrences"]["A.draw.criterion"]
    assert item["pdf"] == [445, 447] and item["printed"] == [422, 424]
    assert item["y"] == 433.3
    assert route["occurrences"]["A.p448-451.orders"]["y"] == 319.0
    assert needs("fld.draw.forward.proof")["fld.draw.cross"] == "apply"
    assert needs("fld.draw.order.proof")["fld.choices.cube-test"] == "apply"
    assert needs("fld.draw.required.proof")["fld.tower.obstruction"] == "apply"
    assert needs("fld.draw.criterion.proof")["fld.draw.reverse"] == "apply"
    assert needs("fld.draw.reverse.proof")["fld.draw.arithmetic"] == "apply"
    assert "fld.draw.reverse" not in needs("fld.draw.order.proof")
    for part in ["double", "ink", "build", "return"]:
        task = "x.fld.draw." + part
        for atom in [task, "fld.draw." + part + "-hint1", "fld.draw." + part + "-hint2"]:
            assert "fld.draw.shortcut.witness" not in needs(atom)
            assert "fld.draw.order" not in needs(atom)
        assert needs(task + ".solution")[task] == "read"


def test_the_failed_converse_uses_a_different_cubic():
    record = read("source.py", "fld.draw.shortcut.witness")
    assert record["appearances"] == ["arche.draw.return.answer"]
    assert "pdf" not in record["occurrences"][record["appearances"][0]]
    witness = needs("fld.draw.shortcut.witness")
    for fact in ["fld.draw.quartic", "fld.draw.block", "top.loops.interval"]:
        assert witness[fact] == "apply"
    assert "fld.choices.cube-test" not in needs("fld.draw.block.proof")
    assert needs("fld.draw.block.proof")["fld.draw.resolvent"] == "apply"
    assert needs("fld.draw.quartic.proof")["ring.content.transfer"] == "apply"
    assert "ring.reduction.test" not in needs("fld.draw.quartic.proof")


def test_public_imports_cover_each_proof_and_distinguish_the_three_bullets():
    report = read("work.py", "coverage", "--edition", "A", "--passage", "A.p448-451",
                  "--unit", "A.xVII.3.5")
    for tag in ["join", "swing", "cross"]:
        part = report["detail"]["parts"]["ink-" + tag]
        assert part["solutions"] == ["x.fld.draw.ink-" + tag + ".solution"]
        assert part["match_status"] == "matched"
    for tag, name in [
        ("join", "join"), ("swing", "swing"), ("cross", "cross"),
        ("step", "quadratic"), ("square", "squareTrick"), ("cut", "cut"),
        ("circles", "cancelCircles"), ("forward", "forward"), ("size", "towerSize"),
        ("required", "required"), ("arithmetic", "arithmetic"), ("reverse", "reverse"),
        ("criterion", "criterion"), ("tile", "squareOrder"), ("order", "impossible"),
        ("quartic", "quarticDegree"), ("resolvent", "forbidCubic"), ("block", "noQuartic"),
    ]:
        entry = report["formal"]["checks"]["fld.draw." + tag + ".proof"]
        assert entry["declaration"] == "Arche.Straightedge." + name
        assert entry["test"] == "tests/straightedge.lean"
        assert entry["status"] == "scope-limited"
    assert report["release"]["completed"] == 0


def test_eisenstein_at_two_rules_out_the_primitive_constant_one():
    # +1 passes the other coefficient conditions. Check the standalone quotation.
    record = read("source.py", "fld.draw.tests")
    rule = record["atoms"]["fld.draw.tests"]["body"]
    assert re.search(r"positive degree|nonconstant|non-constant", rule, re.I)
    for consumer in ["fld.draw.quartic.proof", "fld.draw.return-hint1", "x.fld.draw.return.solution"]:
        assert needs(consumer)["fld.draw.tests"] == "apply"


def test_the_failed_rule_is_a_proposal_to_test_and_never_a_prerequisite():
    record = read("source.py", "x.fld.draw.return")
    for item in ["x.fld.draw.return", "fld.draw.shortcut.witness"]:
        assert "fld.draw.shortcut" not in needs(item)
        assert "power of two" in record["atoms"][item]["body"].lower()
    witness = REPO / "library/atoms/straightedge/fld.draw.shortcut.witness.yaml"
    assert yaml.safe_load(witness.read_text())["refutes"] == "fld.draw.shortcut"
