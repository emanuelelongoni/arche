"""Follow Smith's two diagram conventions and Archē's original square."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_revision_separately_from_the_temperature_example():
    diagram = read("cat.square.paths")
    old = diagram["occurrences"]["S.p071-074.paths"]
    new = diagram["occurrences"]["S.p071-074.revised"]
    assert (old["label"], old["pdf"], old["printed"]) == ("Definition 20", [72, 72], [54, 54])
    assert (new["label"], new["pdf"], new["printed"]) == ("Definition 20*", [74, 74], [56, 56])
    assert old["order"] < new["order"]
    example = read("cat.square.idle.witness")
    assert example["appearances"] == ["arche.square.temperature.answer"]
    assert example["occurrences"]["arche.square.temperature.answer"]["role"] == "independent-solution"


def test_follow_the_typed_reversal_and_the_complete_triangle():
    source = read("cat.square.opposite")
    rule = source["occurrences"]["S.p075-078.opposite"]
    assert (rule["pdf"], rule["printed"], rule["y"]) == ([78, 78], [60, 60], 142)
    correction = read("cat.square.slice")
    assert correction["appearances"] == ["S.p079-082.attempt", "S.p079-082.slice"]
    assert correction["occurrences"]["S.p079-082.slice"]["label"] == "Definition 27 (2)"
    report = run_tool("work.py", "coverage", "--edition", "S", "--unit", "S.p071-074")
    assert report.returncode == 0, report.stderr + report.stdout
    parts = json.loads(report.stdout)["detail"]["passage_maps"]["S.p071-074.paths"]["parts"]
    for part in ["temperature", "note", "triangles"]:
        assert parts[part]["solutions"] == [f"cat.square.{part}.solution"]


def test_keep_the_identity_theorems_and_the_fixed_slice_counterexample_distinct():
    report = read("cat.square.initial.proof")
    assert report["appearances"] == ["arche.square.dual.answer"]
    assert report["successors"]["terminal"] == "cat.square.terminal"
    assert report["successors"]["initial"] == "cat.square.initial"
    assert report["atoms"]["cat.square.return"]["kind"] == "problem"
    assert report["atoms"]["cat.square.one.witness"]["kind"] == "witness"


def test_report_the_scope_of_each_public_import_for_the_square():
    report = run_tool("work.py", "coverage", "--edition", "S", "--passage", "S.p071-074")
    assert report.returncode == 0, report.stderr + report.stdout
    checks = json.loads(report.stdout)["formal"]["checks"]
    for part, name in [
        ("commute", "paths"), ("reverse", "reversed"),
        ("terminal", "terminalIdentity"), ("initial", "initialIdentity"),
    ]:
        proof = checks[f"cat.square.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.SlipSquare.{name}"
        assert proof["test"] == "tests/opposite.lean"
