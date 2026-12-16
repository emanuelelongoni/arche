"""What can be picked up from the two Roman passages after the field visit?"""
import json

from conftest import run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_return_keeps_involution_problem_open_and_counterexample_separate():
    report = read("source.py", "lin.swap.recipe.witness")
    assert report["unit"] == "L.x7.23"
    assert report["occurrences"]["L.x7.23"]["pdf"] == [304, 304]
    answer = report["occurrences"]["L.x7.23.answer"]
    assert answer["pdf"] == [475, 475]
    assert answer["role"] == "supplied-answer"
    appearance, = report["appearances"]
    assert report["occurrences"][appearance]["role"] == "suggested-correction"
    exercise = read("work.py", "coverage", "--edition", "L", "--unit", "L.x7.23")["detail"]
    assert exercise["guide"] == "library/evidence/swap-field.md"
    assert exercise["parts"]["intact"]["status"] == "missing"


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
