"""What can be picked up from the two Roman passages after the field visit?"""
import json

from conftest import run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_return_reaches_the_full_exercise_and_keeps_the_special_counterexample_separate():
    report = read("source.py", "lin.swap.recipe.witness")
    assert report["unit"] == "L.x7.23"
    assert report["occurrences"]["L.x7.23"]["pdf"] == [304, 304]
    answer = report["occurrences"]["L.x7.23.answer"]
    assert answer["pdf"] == [475, 475]
    assert answer["role"] == "supplied-answer"
    appearance, = report["appearances"]
    assert report["occurrences"][appearance]["role"] == "suggested-correction"
    exercise = read("work.py", "coverage", "--edition", "L", "--unit", "L.x7.23")["detail"]
    assert exercise["guide"] == "library/evidence/involution.md"
    assert exercise["parts"]["intact"]["problem"] == "x.lin.swap.involution"
    assert exercise["parts"]["intact"]["solutions"] == ["x.lin.swap.involution.solution"]
    assert exercise["parts"]["intact"]["status"] == "disputed"
    assert exercise["parts"]["plane"]["solutions"] == ["x.lin.involution.plane.solution"]
    assert exercise["parts"]["return"]["solutions"] == ["x.lin.involution.return.solution"]


def test_separate_prompt_answer_obstruction_and_repaired_bijection():
    report = read("source.py", "L.x7.23.answer")
    prompt = report["occurrences"]["L.x7.23"]
    answer = report["occurrences"]["L.x7.23.answer"]
    assert (prompt["printed"], prompt["y"]) == ([298, 298], 633.3)
    assert (answer["printed"], answer["y"]) == ([475, 475], 271.1)
    assert {"forward", "injective", "recipe", "answer"} <= set(answer["parts"])
    assert report["successors"]["recipe"] == "lin.swap.recipe"
    for part, role in (("answer", "supplied-answer"), ("line", "suggested-correction"),
                       ("inverse", "suggested-correction"), ("plane", "original-practice")):
        reverse = read("source.py", report["successors"][part])
        appearance, = reverse["appearances"]
        assert reverse["occurrences"][appearance]["role"] == role


def test_separability_keeps_the_degree_four_polynomial_and_our_application_distinct():
    report = read("source.py", "lin.swap.derivative")
    origin, = report["appearances"]
    assert report["occurrences"][origin]["pdf"] == [205, 205]
    assert report["occurrences"][origin]["printed"] == [212, 212]
    assert report["occurrences"][origin]["role"] == "passage"
    argument = read("source.py", "lin.swap.separable.proof")
    step, = argument["appearances"]
    assert "pdf" not in argument["occurrences"][step]
    assert argument["occurrences"][step]["role"] == "independent-solution"


def test_exact_order_import_leaves_the_unrestricted_request_disputed():
    report = read("work.py", "coverage", "--edition", "L", "--unit", "L.x7.23",
                  "--part", "intact")
    check = report["formal"]["checks"]["lin.involution.order.proof"]
    assert check["declaration"] == "Arche.Involution.exactOrder"
    assert check["status"] == "scope-limited"
    assert report["detail"]["status"] == "disputed"
    assert report["detail"]["step"]["argument"] == "lin.involution.unrestricted.witness"
