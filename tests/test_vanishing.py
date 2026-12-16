"""Trace the two directions of the correspondence and the field counterexample."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(part):
    return yaml.safe_load((REPO / f"library/atoms/vanishing/{part}.yaml").read_text())


def test_separate_the_point_construction_from_the_quoted_reverse_inclusion():
    data = read("geo.vanish.strong")
    assert data["unit"] == "A.p432-435.vanishing"
    strong = data["occurrences"]["A.p432-435.vanishing"]
    assert strong["section"] == "VII.2.3" and strong["pdf"] == [433, 433]
    assert strong["printed"] == [410, 410] and strong["y"] == 311.0
    assert data["atoms"]["geo.vanish.strong"]["kind"] == "statement"
    assert read("geo.vanish.finite.proof")["appearances"] == ["arche.vanish.outsider"]
    assert read("geo.vanish.radical.proof")["appearances"] == ["A.p432-435.point-proof"]
    assert "geo.vanish.strong.proof" not in data["atoms"]
    assert data["gaps"]["inverse"]
    for part in ("finite", "radical", "forward"):
        proof = atom(f"geo.vanish.{part}.proof")
        assert proof["proves"] == f"geo.vanish.{part}"
        assert all(e["atom"] != "geo.vanish.strong" for e in proof["requires"])


def test_two_dots_use_divisibility_and_cancellation_before_any_closure_theorem():
    task = read("x.geo.vanish.dots")
    assert task["appearances"] == ["arche.vanish.dots"]
    assert task["occurrences"]["arche.vanish.dots"]["role"] == "original-practice"
    proof = atom("geo.vanish.pair.proof")
    needs = {e["atom"]: e["capability"] for e in proof["requires"]}
    assert needs["geo.vanish.factor"] == needs["lin.turn.fields"] == "apply"
    assert "geo.vanish.strong" not in needs
    solution = atom("x.geo.vanish.dots.solution")
    assert solution["solves"] == "x.geo.vanish.dots"
    uses = {e["atom"] for e in solution["requires"]}
    assert {"ring.content.domain", "geo.vanish.power", "geo.vanish.pair"} <= uses
    for part in ("dots-hint1", "dots-hint2"):
        hint = atom("geo.vanish." + part)
        assert all(e["reason"] for e in hint["requires"])
        assert "geo.vanish.substitution" in {e["atom"] for e in hint["requires"]}


def test_a_radical_ideal_can_have_too_few_rational_points():
    claim = "geo.vanish.recovery"
    witness = claim + ".witness"
    data = read(claim)
    assert data["atoms"][claim]["refuted_by"] == [witness]
    actual = data["atoms"][witness]
    assert actual["refutes"] == claim
    assert actual["lean"]["declaration"] == "Arche.Vanishing.realFailure"
    needs = {e["atom"]: e["capability"] for e in actual["requires"]}
    assert needs["ring.reduction.quadratic"] == "apply"
    assert claim not in needs
    assert read("x.geo.vanish.field")["appearances"] == ["arche.vanish.field"]
    assert read("x.geo.vanish.field.solution")["appearances"] == ["arche.vanish.field.answer"]
    for part in ("field", "field.solution"):
        deps = {e["atom"] for e in atom("x.geo.vanish." + part)["requires"]}
        assert {"geo.vanish.dictionary", "geo.vanish.power", "geo.vanish.conjugate"} <= deps
        assert claim not in deps
    assert witness in deps
    for part in ("field-hint1", "field-hint2"):
        hint = atom("geo.vanish." + part)
        assert all(e["reason"] for e in hint["requires"])
        assert "lin.turn.fields" in {e["atom"] for e in hint["requires"]}


def test_the_automorphism_is_over_the_actual_base_and_uses_a_located_definition():
    data = read("geo.vanish.conjugate")
    definition = data["occurrences"]["F.p021-024.conjugates"]
    assert definition["pdf"] == [24, 24] and definition["printed"] == [25, 25]
    assert definition["y"] == 449.3
    assert data["appearances"] == ["F.p021-024.conjugates"]
    proof = atom("geo.vanish.exchange.proof")
    needs = {e["atom"]: e["capability"] for e in proof["requires"]}
    assert needs["geo.vanish.conjugation"] == needs["geo.vanish.minimal"] == "apply"
    assert "fld.cube.action" not in needs
    assert proof["lean"]["declaration"] == "Arche.Vanishing.orbit"


def test_public_import_receipts_cover_the_five_arguments_without_closing_the_passages():
    for edition, passage, proofs in (
        ("A", "A.p432-435", {"finite": "finiteReturn", "pair": "twoDots",
                             "radical": "pointTest", "forward": "forward"}),
        ("F", "F.p021-024", {"exchange": "orbit"}),
    ):
        result = run_tool("work.py", "coverage", "--edition", edition,
                          "--passage", passage, "--unit", passage)
        assert result.returncode == 0, result.stderr + result.stdout
        data = json.loads(result.stdout)
        for part, declaration in proofs.items():
            row = data["formal"]["checks"][f"geo.vanish.{part}.proof"]
            assert row["declaration"] == "Arche.Vanishing." + declaration
            assert row["status"] == "scope-limited"
            assert row["test"] == "tests/vanishing.lean"
        assert data["release"]["completed"] == 0
