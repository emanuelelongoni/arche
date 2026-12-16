"""Follow a book exercise into a new investigation without conflating them."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_trace_the_equivalence_back_to_the_intact_question():
    record = read("B.x2.1")
    assert record["assignment"] == "M061"
    assert record["passage"] == "B.p051-054"
    question = record["occurrences"]["B.x2.1"]
    assert question["pdf"] == [53, 53]
    assert question["printed"] == [53, 53]
    assert question["role"] == "prompt"
    assert read("top.trace.test.proof")["appearances"] == ["arche.trace.colours"]


def test_trace_the_printed_argument_separately_from_the_added_continuum():
    record = read("B.p039-042.trace")
    assert record["assignment"] == "M061"
    assert record["passage"] == "B.p039-042"
    for label, page in (("Definition 2.1", 39), ("Definition 2.2", 40),
                        ("Theorem 2.1", 40), ("Theorem 2.5", 42)):
        occurrence, = [v for v in record["occurrences"].values() if v.get("label") == label]
        assert occurrence["pdf"] == [page, page]
        assert occurrence["printed"] == [page, page]
    for part in ("close", "obstruction"):
        assert read(f"top.trace.{part}.proof")["appearances"] == [f"arche.trace.{part}"]
    for part in ("journey", "wall", "fold"):
        assert read(f"x.top.trace.{part}")["appearances"] == ["arche.trace.tasks"]


def coverage(passage, key):
    report = run_tool("work.py", "coverage", "--edition", "B", "--passage", passage, "--unit", key)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def test_keep_the_quoted_and_new_work_apart_in_chapter_two():
    owner = "B.p039-042"
    key = "B.p039-042.trace"
    chapter = coverage(owner, owner)
    tasks = chapter["detail"]["passage_maps"][key]["parts"]
    for part in ("wall", "fold", "journey"):
        assert tasks[part]["solutions"] == [f"x.top.trace.{part}.solution"]
    continuation = coverage("B.p043-046", "B.p043-046")
    assert continuation["detail"]["backlinks"][key]["owner"] == owner
    assert "B.p043-046.sine" in continuation["detail"]["backlinks"][key]["occurrences"]
    checks = chapter["formal"]["checks"]
    for role, name in (("close", "closeTrace"), ("whole", "curveConnected"),
                       ("compact", "curveCompact"), ("last", "lastZero"),
                       ("obstruction", "obstruction"), ("printed", "printed"),
                       ("escape", "escapes"), ("descend", "sameReport")):
        result = checks[f"top.trace.{role}.proof"]
        assert result["status"] == "scope-limited"
        assert result["declaration"] == f"Arche.SineCurve.{name}"
        assert result["test"] == "tests/sine_curve.lean"
    exercise = coverage("B.p051-054", "B.x2.1")
    assert exercise["formal"]["checks"]["top.trace.test.proof"]["status"] == "scope-limited"
    assert exercise["detail"]["parts"]["colour"]["solutions"] == ["x.top.trace.colour.solution"]
