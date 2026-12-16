"""Roman IV 9–10 through the public source and catalogue interfaces."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    report = run_tool(*args)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def atom(name):
    return yaml.safe_load((REPO / f"library/atoms/indets/{name}.yaml").read_text())


def needs(name):
    return {entry["atom"]: entry["capability"] for entry in atom(name)["requires"]}


def test_the_three_slots_are_original_and_the_basis_caution_is_located():
    task = read("source.py", "x.fld.indets.pairs")
    assert task["assignment"] == "M046"
    assert task["appearances"] == ["arche.indets.pairs"]
    assert task["occurrences"]["arche.indets.pairs"]["role"] == "original-practice"
    definition = read("source.py", "fld.indets.basis-test")
    roman = definition["occurrences"]["F.indets.basis"]
    assert (roman["pdf"], roman["printed"], roman["y"]) == ([183, 183], [188, 188], 317.7)
    assert "basis-test" in roman["parts"]
    note = definition["occurrences"]["arche.indets.caution"]
    assert note["role"] == "suggested-correction"
    assert "pdf" not in note
    assert needs("fld.indets.original.proof")["ring.forced.arithmetic"] == "apply"
    assert needs("fld.indets.left.proof")["fld.indets.original"] == "apply"
    assert needs("fld.indets.right.proof")["fld.indets.original"] == "apply"
    for name in ("pairwise", "separate"):
        assert atom("fld.indets." + name + ".witness")["refutes"] == "fld.indets." + name
    for name in task["successors"].values():
        assert not {"fld.indets.pairwise", "fld.indets.separate"}.intersection(needs(name))


def test_coefficients_and_prerequisites_change_at_the_point_of_use():
    given = read("source.py", "fld.indets.criterion")
    quote = given["occurrences"]["F.indets.criterion"]
    assert (quote["pdf"], quote["printed"], quote["y"]) == ([182, 183], [187, 188], 413.0)
    for name in ["x.fld.indets.base", "fld.indets.base-hint1"]:
        assert "fld.indets.criterion" not in needs(name)
    assert needs("fld.indets.base-hint2")["fld.indets.criterion"] == "apply"
    assert needs("fld.indets.remaining.proof")["fld.indets.criterion"] == "apply"
    assert needs("fld.indets.remaining.proof")["fld.indets.left"] == "apply"
    assert needs("fld.indets.remaining.proof")["fld.indets.original"] == "apply"
    assert needs("x.fld.indets.base.solution")["fld.indets.right"] == "apply"
    assert needs("x.fld.indets.base.solution")["fld.indets.shift"] == "apply"
    for name in ["fld.indets.shift", "fld.indets.shift.proof", "fld.indets.base-hint1",
                 "fld.indets.base-hint2", "x.fld.indets.base", "x.fld.indets.base.solution"]:
        assert needs(name)["fld.indets.coefficients"] == "read"


def test_sum_product_attribution_does_not_assign_the_new_proof_to_the_source():
    origin = read("source.py", "fld.indets.history")
    note = origin["occurrences"]["F.indets.half"]
    assert (note["pdf"], note["printed"], note["y"]) == ([189, 189], [195, 195], 580.8)
    for name in ("clue", "quadratic"):
        proof = read("source.py", "fld.indets." + name + ".proof")
        assert proof["appearances"] == ["arche.indets.product.answer"]
        assert "fld.indets.history" not in needs("fld.indets." + name + ".proof")
        assert needs("x.fld.indets.product.solution")["fld.indets." + name] == "apply"
    assert needs("fld.indets.product-hint1")["fld.indets.clues"] == "read"
    assert needs("fld.indets.product-hint2")["fld.indets.slots"] == "read"


def test_preserve_the_printed_modern_relation_alongside_the_historical_account():
    result = read("source.py", "fld.indets.quadratic")
    modern = result["occurrences"]["F.indets.modern"]
    assert (modern["pdf"], modern["printed"], modern["y"]) == ([190, 190], [196, 196], 197.0)
    assert result["appearances"] == ["F.indets.modern", "arche.indets.product.answer"]
    assert read("source.py", "fld.indets.quadratic.proof")["appearances"] == [
        "arche.indets.product.answer"]


def test_public_imports_are_scoped_and_do_not_approve_the_assignment():
    report = read("work.py", "coverage", "--edition", "F", "--passage", "F.p180-183",
                  "--unit", "F.p180-183")
    checks = report["formal"]["checks"]
    for target, declaration in [
        ("generating", "basisOfGeneration"), ("original", "original"),
        ("left", "keepFirst"), ("right", "keepSecond"), ("relation", "relation"),
        ("basis", "basis"), ("fixed", "paid"), ("shift", "newEquation"),
        ("remaining", "remaining"), ("tower", "tower"), ("single", "changeBase"),
        ("clue", "constraintTest"), ("quadratic", "quadraticTest")
    ]:
        entry = checks["fld.indets." + target + ".proof"]
        assert entry["declaration"] == "Arche.Indets." + declaration
        assert entry["test"] == "tests/indets.lean"
        assert entry["status"] == "scope-limited"
    mapped = report["detail"]["passage_maps"]["F.p180-183.indets"]["parts"]
    for name in ("pairs", "base", "product"):
        assert mapped[name]["solutions"] == [f"x.fld.indets.{name}.solution"]
    assert report["release"]["completed"] == 0


def test_each_use_of_the_basis_selects_its_own_conclusion():
    def reason(name):
        return next(edge["reason"] for edge in atom(name)["requires"]
                    if edge["atom"] == "fld.indets.basis")

    tower = reason("fld.indets.tower.proof")
    pair = reason("x.fld.indets.pairs.solution")
    base = reason("x.fld.indets.base.solution")
    # The counterexample does need both generation and all three singleton tests.
    full = reason("fld.indets.separate.witness")
    assert len({tower, pair, base, full}) == 4
    assert "x" in base and "coefficients" in base
    assert "x" in tower and "y" in tower and "E" in tower
    assert "basis" in pair
    assert "−x" in atom("x.fld.indets.base.solution")["body"]
