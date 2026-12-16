"""Trace B's two characterisations separately from the new challenge."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_trace_both_directions_and_keep_the_wrong_proposal_out_of_chapter_one():
    report = read("B.p030-033.arrows")
    assert report["assignment"] == "M060"
    for label, page in (("Theorem 1.3", 32), ("Theorem 1.4", 34)):
        entry, = [v for v in report["occurrences"].values() if v.get("label") == label]
        assert entry["pdf"] == [page, page]
        assert entry["printed"] == [page - 1, page - 1]
        assert entry["role"] == "passage"
    assert read("top.choice.finest.witness")["appearances"] == ["arche.choice.cards"]
    assert read("top.choice.map-in.proof")["appearances"] == ["arche.choice.initial"]
    assert read("top.choice.map-out.proof")["appearances"] == ["arche.choice.final"]
    assert read("top.limits.pullback.finest")["unit"] == "B.p079-082.squares"


def coverage(unit):
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", unit, "--unit", unit)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_return_from_the_summary_without_counting_a_second_copy_or_a_book_exercise():
    unit = "B.p030-033.arrows"
    report = coverage("B.p030-033")
    assert report["source"]["starts"]["of"] == 0
    tasks = report["detail"]["passage_maps"][unit]["parts"]
    for part in ("cards", "maps", "entrances", "wire"):
        assert tasks[part]["solutions"] == [f"x.top.choice.{part}.solution"]
    continuation = coverage("B.p034-037")
    assert continuation["detail"]["backlinks"][unit]["owner"] == "B.p030-033"
    assert "B.p034-037.directions" in continuation["detail"]["backlinks"][unit]["occurrences"]
    assert unit not in continuation["source"].get("passage_maps", [])
    assert continuation["source"]["starts"]["of"] == 11


def test_inspect_scope_of_the_two_criteria_and_the_card_repairs():
    checks = coverage("B.p030-033")["formal"]["checks"]
    for part, declaration in [
        ("least", "least"), ("map-in", "mapIn"), ("greatest", "greatest"),
        ("map-out", "mapOut"), ("copy", "copyTest"), ("revisit", "caught"),
        ("swapped-readers", "newReaders"), ("swapped-entrances", "newEntrances"),
    ]:
        entry = checks[f"top.choice.{part}.proof"]
        assert entry["status"] == "scope-limited"
        assert entry["declaration"] == f"Arche.TwoMaps.{declaration}"
        assert entry["test"] == "tests/two_maps.lean"
