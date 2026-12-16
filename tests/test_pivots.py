"""Roman I 10–12. Public source, catalogue and coverage."""
import json

import yaml
from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def needs(atom):
    record = REPO / f"library/atoms/pivots/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_exchange_derivation_is_ours_and_the_row_rules_have_separate_dependencies():
    source = read("source.py", "lin.pivot.exchange.proof")
    assert source["assignment"] == "M035"
    assert source["appearances"] == ["arche.pivot.exchange"]
    assert source["occurrences"]["arche.pivot.exchange"]["role"] == "independent-solution"
    for name, y in (("scale", 536.1), ("exchange", 620.1), ("adjust", 72.9)):
        row = source["occurrences"]["L.p389-392." + name]
        assert row["pdf"] == ([391, 391] if name == "adjust" else [390, 390])
        assert row["y"] == y
        assert needs(f"lin.pivot.{name}.proof")["lin.pivot.linear"] == "apply"
        assert ("lin.pivot.alternating" in needs(f"lin.pivot.{name}.proof")) == (name != "scale")
    assert "lin.pivot.exchange" not in needs("x.lin.pivot.rules")


def test_the_parameter_is_new_and_invertibility_enters_only_for_the_last_pivot():
    source = read("source.py", "lin.pivot.fall.proof")
    assert source["appearances"] == ["arche.pivot.last.answer"]
    assert source["occurrences"]["L.p389-392.unit"]["y"] == 274.5
    for name in ("sign", "last"):
        task = f"x.lin.pivot.{name}"
        assert "lin.pivot.exchange" not in needs(task)
        assert needs(task + ".solution")["lin.pivot.adjust"] == "apply"
        assert ("lin.pivot.unit" in needs(task + ".solution")) == (name == "last")
        for number in [1, 2]:
            assert needs(f"lin.pivot.{name}-hint{number}")[task] == "read"
    assert needs("lin.pivot.sign-hint2")["lin.pivot.exchange"] == "apply"
    assert "lin.pivot.unit" not in needs("lin.pivot.clear.proof")
    assert needs("lin.pivot.fall.proof")["lin.pivot.unit"] == "apply"


def test_the_row_space_proof_and_its_reversal_stay_distinct_from_the_book_argument():
    source = read("source.py", "lin.pivot.unique.proof")
    row = source["occurrences"]["L.p377-380.unique"]
    assert (row["pdf"], row["printed"], row["y"]) == ([377, 379], [373, 375], 412.9)
    assert source["appearances"] == ["arche.pivot.unique.answer"]
    assert "lin.pivot.free" not in needs("x.lin.pivot.unique")
    assert needs("lin.pivot.unique.proof")["lin.pivot.free"] == "apply"
    for part in ("lin.pivot.unique", "lin.pivot.unique.proof", "lin.pivot.unique-hint2",
                 "x.lin.pivot.unique.solution"):
        assert "lin.pivot.product" in needs(part)
        assert "lin.pivot.unit" not in needs(part)


def test_only_the_fifth_exercise_has_a_printed_answer():
    for number, name, y in ((5, "swap", 326.8), (6, "choice", 391.3)):
        task = f"x.lin.pivot.{name}"
        source = read("source.py", task)
        key = f"L.x12.{number}"
        assert source["appearances"] == [key]
        prompt = source["occurrences"][key]
        assert (prompt["role"], prompt["pdf"], prompt["printed"], prompt["y"]) == (
            "prompt", [412, 412], [409, 409], y)
        assert needs(task)["lin.pivot.lu"] == "read"
        assert "lin.pivot.unique" not in needs(task)
        assert needs(task + ".solution")["lin.pivot.product"] == "apply"
        for level in [1, 2]:
            assert needs(f"lin.pivot.{name}-hint{level}")[task] == "read"
        answers = [r for r in source["occurrences"].values() if r["role"] == "supplied-answer"]
        if number == 5:
            answer, = answers
            assert (answer["pdf"], answer["y"]) == ([481, 482], 637.1)
        else:
            assert not answers
    assert needs("lin.pivot.compare.proof")["lin.pivot.unique"] == "apply"
    assert "lin.pivot.unique" not in needs("lin.pivot.only.witness")


def test_the_finite_field_application_and_the_introductory_derivation_can_be_skipped():
    group = needs("lin.pivot.count")
    assert group["lin.pivot.unique"] == "apply"
    assert group["x.grp.linear.order-of-gl.19"] == "read"
    for name in ("sign", "last", "rules", "unique", "choice", "swap"):
        assert not any(key.startswith("grp.") for key in needs("x.lin.pivot." + name))
    derivation = needs("x.lin.pivot.rules.solution")
    assert derivation["lin.pivot.linear"] == derivation["lin.pivot.alternating"] == "apply"
    assert needs("lin.pivot.exchange.proof")["lin.pivot.rows"] == "apply"
    assert needs("lin.pivot.two.proof")["lin.pivot.char"] == "apply"


def test_ten_public_imports_remain_separate_from_writer_and_release_judgements():
    for passage, expected in (
        ("L.p377-380", {"free": "freeColumn", "unique": "uniqueForm"}),
        ("L.p389-392", {"scale": "scale", "exchange": "exchange", "adjust": "adjust",
                       "two": "charTwo", "clear": "clearDown", "fall": "lastPivot"}),
        ("L.p409-412", {"blocked": "noLU", "compare": "contrast"}),
    ):
        report = read("work.py", "coverage", "--edition", "L", "--passage", passage)
        for part, declaration in expected.items():
            entry = report["formal"]["checks"][f"lin.pivot.{part}.proof"]
            assert entry["status"] == "scope-limited"
            assert entry["test"] == "tests/pivots.lean"
            assert entry["declaration"] == "Arche.Pivots." + declaration
        assert report["release"]["completed"] == 0


def test_rules_read_invertibility_without_the_nonvanishing_test():
    for part in ("x.lin.pivot.rules", "x.lin.pivot.rules.solution"):
        requirements = needs(part)
        assert requirements["lin.pivot.invertible"] == "read"
        assert "lin.pivot.unit" not in requirements
    assert needs("lin.pivot.invertible") == {"lin.pivot.product": "read"}
    assert read("source.py", "lin.pivot.invertible")["appearances"] == ["arche.pivot.rules"]
    assert needs("lin.pivot.unit")["lin.pivot.invertible"] == "read"
