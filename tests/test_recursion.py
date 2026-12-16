"""Follow a failed device and Smith’s two challenges at their published boundaries."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_separate_the_dial_from_the_definition_it_tests():
    definition = read("cat.recursion.nno")
    assert definition["assignment"] == "M023"
    assert definition["passage"] == "S.p242-245"
    loc = definition["occurrences"]["S.p242-245.nno"]
    assert loc["pdf"] == [243, 244] and loc["printed"] == [225, 226]
    assert loc["label"] == "Definition 102"
    assert read("cat.recursion.dial.witness")["appearances"] == ["arche.recursion.paint.answer"]


def test_find_both_questions_and_their_separate_answers():
    data = read("cat.recursion.parameter")
    assert data["passage"] == "S.p250-253"
    occ = data["occurrences"]
    assert occ["S.p250-253.numerals"]["role"] == "prompt"
    assert occ["S.p250-253.finish"]["role"] == "prompt"
    assert occ["S.p250-253.sketch"]["pdf"] == [250, 251]
    assert occ["S.p250-253.interlude"]["printed"] == [234, 235]
    assert read("cat.recursion.parameter.proof")["appearances"] == [
        "S.p250-253.sketch", "arche.recursion.arrows.answer"]
    assert read("cat.recursion.addition.proof")["appearances"] == ["arche.recursion.ticket.answer"]


def test_follow_the_proofs_and_solutions_in_each_open_survey():
    for unit, names, exercises in [
        ("S.p242-245", ["iterator"], ["paint"]),
        ("S.p246-249", ["rows", "addition"], ["ticket", "stage"]),
        ("S.p250-253", ["parameter", "numbers"], ["finish", "check"]),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "S", "--passage", unit,
                          "--unit", unit)
        assert result.returncode == 0, result.stderr + result.stdout
        data = json.loads(result.stdout)
        for part in names:
            status = data["formal"]["checks"][f"cat.recursion.{part}.proof"]
            assert status["status"] == "scope-limited"
            assert status["declaration"] == "Arche.Recursion." + part
            assert status["test"] == "tests/recursion.lean"
        for task in exercises:
            maps = data["detail"]["passage_maps"].values()
            assert any(row["parts"].get(task, {}).get("solutions") ==
                       [f"cat.recursion.{task}.solution"] for row in maps)
        assert data["release"]["completed"] == 0
