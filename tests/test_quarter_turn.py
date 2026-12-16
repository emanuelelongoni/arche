"""Roman I 4.11, printed and new work on their own terms."""
import json

from conftest import run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_one_turn_keeps_the_printed_fields_separate_from_the_new_return():
    report = read("source.py", "lin.turn.spectrum")
    assert report["assignment"] == "M031"
    assert report["edition"]["code"] == "L"
    assert report["edition"]["version"] == "2.2.0"
    example = report["occurrences"]["L.p175-178.turn"]
    assert example["role"] == "passage"
    assert (example["pdf"], example["printed"], example["y"]) == ([178, 178], [168, 168], 534.9)
    assert "L.p175-178.turn" in report["appearances"]
    assert {report["successors"][part] for part in example["parts"]} >= {
        "lin.turn.clock", "lin.turn.spectrum", "lin.turn.characteristic"}
    original = read("source.py", "x.lin.turn.arrows")
    prompt, = original["appearances"]
    assert original["occurrences"][prompt]["role"] == "original-practice"
    assert "pdf" not in original["occurrences"][prompt]
    block = read("work.py", "coverage", "--edition", "L", "--unit", "L.p175-178",
                 "--passage", "L.p175-178")
    parts = block["detail"]["passage_maps"]["L.p175-178.turn"]["parts"]
    assert parts["arrows"]["solutions"] == ["x.lin.turn.arrows.solution"]
    assert block["release"]["completed"] == 0


def test_intact_exercise_and_selected_answer_are_distinct_from_the_added_task():
    report = read("source.py", "L.x4.9")
    prompt = report["occurrences"]["L.x4.9"]
    printed = report["occurrences"]["L.x4.9.answer"]
    assert prompt["role"] == "prompt" and prompt["parts"] == ["nine"]
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([199, 199], [189, 189], 197.7)
    assert printed["role"] == "supplied-answer"
    assert (printed["pdf"], printed["printed"], printed["y"]) == ([466, 466], [466, 466], 588.4)
    assert "shortest" not in printed["parts"]
    chapter = read("source.py", "lin.turn.minimal")
    assert chapter["assignment"] == "M033"
    assert chapter["occurrences"][chapter["unit"]]["pdf"] == [284, 284]
    result = read("work.py", "coverage", "--edition", "L", "--unit", "L.x4.9",
                  "--passage", "L.p199-201")
    for task in ("nine", "shortest"):
        assert result["detail"]["parts"][task]["solutions"] == [f"x.lin.turn.{task}.solution"]
    assert result["release"]["completed"] == 0


def test_the_new_eigenvector_argument_is_not_ascribed_to_roman():
    result = read("source.py", "lin.turn.families")
    assert result["appearances"] == ["arche.turn.split"]
    original = result["occurrences"]["arche.turn.split"]
    assert original["role"] == "independent-solution"
    assert "families.proof" in original["parts"]


def test_conjugation_definition_retains_its_earlier_owner():
    report = read("source.py", "lin.turn.similarity")
    assert report["assignment"] == "M030"
    definition = report["occurrences"][report["unit"]]
    assert (definition["pdf"], definition["printed"], definition["y"]) == ([127, 127], [115, 115], 457.8)


def test_public_imports_cover_each_proof_without_granting_review():
    routes = {
        "L.p175-178": {
            "preserve": "extendTick", "families": "allComplex", "spectrum": "fieldSpectra",
            "plane": "planeAgain", "characteristic": "clockDet", "least": "clockMin",
        },
        "L.p199-201": {
            "answer": "nine", "repeated": "repeated", "identity": "identityMin",
            "shear-min": "shearMin",
        },
    }
    for passage, expected in routes.items():
        block = read("work.py", "coverage", "--edition", "L", "--passage", passage)
        for part, declaration in expected.items():
            check = block["formal"]["checks"][f"lin.turn.{part}.proof"]
            assert check["status"] == "scope-limited"
            assert check["declaration"] == "Arche.QuarterTurn." + declaration
        assert block["release"]["completed"] == 0
