"""Roman I 8–9 through the public catalogue and source reports."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def needs(atom):
    record = REPO / f"library/atoms/channels/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_report_is_original_and_the_count_specialises_roman():
    roman = read("source.py", "lin.channels.drops")
    assert roman["assignment"] == "M034" and roman["edition"]["code"] == "L"
    theorem = roman["occurrences"]["L.p370-373.count"]
    assert (theorem["pdf"], theorem["printed"], theorem["y"]) == ([373, 373], [368, 368], 170.3)
    assert "drops" in theorem["parts"]
    task = read("source.py", "x.lin.channels.report")
    assert task["appearances"] == ["arche.channels.report"]
    original = task["occurrences"]["arche.channels.report"]
    assert original["role"] == "original-practice" and "pdf" not in original
    assert "lin.channels.drops" not in needs("x.lin.channels.report")
    assert needs("x.lin.channels.report.solution")["lin.channels.drops"] == "apply"
    assert needs("lin.channels.drops.proof")["lin.channels.rises"] == "apply"
    assert needs("lin.channels.count.proof")["lin.channels.iterate"] == "apply"
    assert needs("lin.channels.count.proof")["lin.maps.coordinates"] == "apply"


def test_keep_the_strict_inequality_separate_from_the_proposed_reading():
    source = read("source.py", "lin.channels.legend")
    definition = source["occurrences"]["L.p370-373.legend"]
    assert (definition["pdf"], definition["printed"], definition["y"]) == ([372, 372], [367, 367], 270.9)
    assert source["occurrences"]["L.p370-373.subtract"]["y"] == 606.1
    assert source["occurrences"]["arche.channels.repair"]["role"] == "suggested-correction"
    diagnosis = read("source.py", "lin.channels.literal.witness")
    assert diagnosis["appearances"] == ["arche.channels.diagnosis"]
    assert needs("lin.channels.literal.witness")["lin.channels.legend"] == "read"
    assert needs("lin.channels.repair")["lin.channels.drops"] == "apply"
    assert "lin.channels.literal" not in needs("lin.channels.drops.proof")


def test_pair_needs_the_polynomial_theorem_only_for_the_solution():
    claim = read("source.py", "lin.channels.label.witness")
    assert claim["appearances"] == ["arche.channels.distinguish"]
    assert needs("x.lin.channels.pair")["lin.turn.det"] == "read"
    for part in ["x.lin.channels.pair", "lin.channels.pair-hint1", "lin.channels.pair-hint2"]:
        assert "lin.channels.count" not in needs(part)
        assert "lin.channels.spectral" not in needs(part)
    for part in ["x.lin.channels.pair.solution", "lin.channels.label.witness"]:
        assert needs(part)["lin.channels.count"] == "apply"
        assert needs(part)["lin.channels.charpoly"] == "apply"
        assert needs(part)["lin.channels.iterate"] == "apply"


def test_normal_operator_route_separates_the_demand_from_the_optional_proof():
    reading = read("source.py", "lin.channels.spectral")
    claim = reading["occurrences"]["L.p314-317.eigenbasis"]
    assert (claim["pdf"], claim["printed"], claim["y"]) == ([314, 314], [309, 309], 404.3)
    assert read("source.py", "lin.channels.spectral.proof")["appearances"] == ["arche.channels.gather"]
    assert needs("x.lin.channels.audit")["lin.channels.normal"] == "read"
    for part in ["x.lin.channels.audit", "lin.channels.audit-hint1"]:
        assert "lin.channels.spectral" not in needs(part)
    assert needs("lin.channels.audit-hint2")["lin.channels.spectral"] == "apply"
    assert needs("lin.channels.return.proof")["lin.channels.spectral"] == "apply"
    assert needs("x.lin.channels.audit.solution")["lin.channels.power"] == "apply"
    assert needs("lin.channels.fill.proof")["grp.linear.eigenvalue-over-algebraically-closed-field"] == "apply"
    assert needs("lin.channels.fill.proof")["lin.channels.closed"] == "apply"
    assert needs("lin.channels.spectral.proof")["grp.linear.orthogonal-complement-decomposition"] == "apply"
    assert needs("lin.channels.adjoint.proof")["lin.rail.slots"] == "apply"
    assert needs("lin.channels.separate.proof")["lin.channels.adjoint"] == "apply"
    for part in ["x.lin.channels.report", "lin.channels.count.proof", "lin.channels.drops", "x.lin.channels.pair"]:
        assert "lin.channels.spectral" not in needs(part)
        assert "lin.channels.normal" not in needs(part)


def test_public_work_reports_keep_scope_and_each_problem_solution():
    for unit, names, problems in [
        ("L.p370-373.count", {"iterate": "iterate", "count": "count", "rises": "rises",
                              "drops": "drops", "sign": "signKernel", "twice": "twiceMiddle"},
         ["report", "pair"]),
        ("L.p366-369.channels", {"power": "splitPower"}, []),
        ("L.p322-325.orthogonal", {"adjoint": "onEigen", "separate": "separate"}, []),
        ("L.p314-317.eigenbasis", {"fill": "fill", "spectral": "orthonormal",
                                   "return": "returnToReport"}, ["audit"]),
    ]:
        passage = unit.rsplit(".", 1)[0]
        report = read("work.py", "coverage", "--edition", "L", "--passage", passage, "--unit", passage)
        for part, declaration in names.items():
            entry = report["formal"]["checks"][f"lin.channels.{part}.proof"]
            assert entry["declaration"] == "Arche.Channels." + declaration
            assert entry["status"] == "scope-limited"
            assert entry["test"] == "tests/channels.lean"
        for part in problems:
            item = report["detail"]["passage_maps"][unit]["parts"][part]
            assert item["solutions"] == [f"x.lin.channels.{part}.solution"]
        assert report["release"]["completed"] == 0
