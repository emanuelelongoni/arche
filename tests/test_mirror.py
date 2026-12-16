"""Round trips through the public catalogue from Aluffi II and the new exercise."""
import json

from conftest import run_tool


def read(tool, *args):
    report = run_tool(tool + ".py", *args)
    assert report.returncode == 0, report.stderr + report.stdout
    return json.loads(report.stdout)


def test_trace_the_mapping_problem_and_keep_the_clock_separate_from_the_book():
    target = read("source", "grp.mirror.extension")
    assert target["appearances"] == ["A.p092-095.extension", "A.p096-099.prop-5-2"]
    assert target["occurrences"]["A.p092-095.extension"]["printed"] == [71, 71]
    assert target["occurrences"]["A.p096-099.prop-5-2"]["pdf"] == [96, 97]
    assert target["successors"]["extension.proof"] == "grp.mirror.extension.proof"
    practice = read("source", "x.grp.mirror.clock")
    assert practice["appearances"] == ["arche.mirror.clock"]
    assert practice["occurrences"]["arche.mirror.clock"]["role"] == "original-practice"
    assert practice["successors"]["clock.solution"] == "x.grp.mirror.clock.solution"
    assert read("source", "grp.mirror.automatic.witness")["appearances"] == [
        "arche.mirror.readings"]


def test_follow_the_proposition_and_presentation_without_claiming_the_two_lists():
    for passage, occurrence, original in [
        ("A.p096-099", "A.p096-099.prop-5-2", "A.p096-099.tallies"),
        ("A.p120-123", "A.p120-123.pair", "A.p120-123.words"),
    ]:
        report = read("work", "coverage", "--edition", "A", "--passage", passage)
        assert original in report["source"]["passage_maps"]
        link = report["rows"][passage]["backlinks"]["A.p092-095.extension"]
        assert link == {"owner": "A.p092-095", "occurrences": [occurrence]}
        assert "grp.mirror.extension.proof" not in report["formal"]["checks"]


def test_catalogue_checks_word_and_clock_answers():
    result = run_tool("validate_atoms.py", "--report")
    assert result.returncode == 0, result.stderr + result.stdout
    assert "mirror" in result.stdout


def test_two_scoped_imports_for_the_opening_problem_and_no_numbered_exercise_credit():
    report = read("work", "coverage", "--edition", "A", "--passage", "A.p092-095")
    checks = report["formal"]["checks"]
    for part in ("extension", "descent"):
        check = checks[f"grp.mirror.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == f"Arche.Mirror.{part}"
        assert check["test"] == "tests/mirror.lean"
    assert report["rows"]["A.p092-095"]["source"] == "partial"
    assert report["rows"]["A.p092-095"]["parts"]["A.p092-095.extension/clock"] == "draft"
