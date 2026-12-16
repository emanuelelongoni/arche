"""Trace Smith's diagrams to the public drafts and back."""

import json

from conftest import run_tool


def read(key):
    report = run_tool("source.py", key)
    assert report.returncode == 0, report.stderr + report.stdout
    return json.loads(report.stdout)


def test_trace_through_the_two_sided_laws_to_the_set_result():
    record = read("cat.internal.set.proof")
    assert record["unit"] == "S.p143-146.internal"
    assert record["occurrences"]["S.p143-146.assoc"]["pdf"] == [144, 144]
    assert record["occurrences"]["S.p143-146.unit"]["printed"] == [126, 127]
    assert record["occurrences"]["S.p143-146.inverse"]["pdf"] == [145, 145]
    assert record["occurrences"]["S.p143-146.set"]["label"] == "Theorem 60 and converse"
    assert record["appearances"] == [
        "S.p143-146.assoc", "S.p143-146.unit", "S.p143-146.inverse",
        "S.p143-146.set", "arche.internal.paths.answer"
    ]
    assert record["successors"]["group"] == "cat.internal.group"


def test_separate_the_printed_top_result_from_the_new_argument_and_return():
    report = read("cat.internal.top")
    assert report["occurrences"]["S.p143-146.top"]["label"] == "Theorem 61(1)"
    assert report["occurrences"]["S.p143-146.top"]["pdf"] == [146, 146]
    assert read("cat.internal.top.proof")["appearances"] == ["arche.internal.moving.answer"]
    assert read("cat.internal.return.proof")["appearances"] == ["arche.internal.moving.answer"]
    assert report["atoms"]["cat.internal.automatic.witness"]["kind"] == "witness"
    result = run_tool("work.py", "coverage", "--edition", "S", "--unit", "S.p143-146")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["S.p143-146.internal"]["parts"]
    for part in ["paths", "unit", "moving"]:
        assert parts[part]["solutions"] == [f"cat.internal.{part}.solution"]


def test_all_six_proofs_have_scope_limited_imports():
    report = run_tool("work.py", "coverage", "--edition", "S", "--passage", "S.p143-146")
    assert report.returncode == 0, report.stderr + report.stdout
    checks = json.loads(report.stdout)["formal"]["checks"]
    for part, declaration in [
        ("regroup", "Products.roundTrips"), ("point", "point"), ("set", "inSets"),
        ("unique", "Products.unitUnique"), ("top", "inTop"), ("return", "noTopology")
    ]:
        proof = checks[f"cat.internal.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["test"] == "tests/internal_groups.lean"
        assert proof["declaration"] == f"Arche.InternalGroups.{declaration}"
