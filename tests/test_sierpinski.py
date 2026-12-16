"""Follow the chapter 0 question to the chapter 1 example and the original work."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_trace_the_printed_key_and_keep_the_second_team_out_of_the_book():
    report = read("B.p022-025.sierpinski")
    assert report["assignment"] == "M060"
    setup = read("B.p005-008.inverse-images")
    assert setup["assignment"] == "M059"
    definitions = setup["occurrences"]["B.p005-008.inverse-images"]
    assert definitions["pdf"] == [5, 5]
    assert definitions["label"] == "Definition 0.3"
    example = report["occurrences"]["B.p022-025.sierpinski"]
    assert example["label"] == "Example 1.9"
    assert example["pdf"] == [24, 24]
    assert example["printed"] == [23, 23]
    assert report["successors"]["classify"] == "top.sierpinski.classify"
    assert read("top.sierpinski.classify")["appearances"] == ["B.p022-025.sierpinski"]
    assert read("top.sierpinski.switch.witness")["appearances"] == ["arche.sierpinski.repair"]
    assert read("top.sep.example")["unit"] == "B.p047-050.separation"


def coverage(passage):
    result = run_tool("work.py", "coverage", "--edition", "B",
                      "--passage", passage, "--unit", passage)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_return_to_the_four_tasks_without_counting_a_printed_exercise():
    report = coverage("B.p005-008")
    parts = report["detail"]["passage_maps"]["B.p005-008.inverse-images"]["parts"]
    for part in ("file", "change", "move", "column"):
        assert parts[part]["solutions"] == [f"x.top.sierpinski.{part}.solution"]
    assert read("top.sierpinski.audit.proof")["appearances"] == ["arche.sierpinski.audit"]
    assert read("top.sierpinski.columns.proof")["appearances"] == ["arche.sierpinski.columns"]
    assert read("top.family.test")["unit"] == "B.p102-105.family"
