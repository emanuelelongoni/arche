"""A reader can distinguish Smith's argument from the gallery problems."""
import json

from conftest import run_tool


def read(tool, *args):
    result = run_tool(tool, *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_both_inverse_calculations_and_the_task_that_uses_them():
    source = read("source.py", "cat.yoneda.core.proof")
    assert source["assignment"] == "M026"
    assert source["appearances"] == ["S.p369-372.inverses"]
    inverse = source["occurrences"]["S.p369-372.inverses"]
    assert inverse["pdf"] == [371, 371] and inverse["printed"] == [353, 353]
    assert inverse["section"] == "39.2(c)"
    task = read("source.py", "x.cat.yoneda.input")
    assert task["appearances"] == ["arche.yoneda.input"]
    assert task["occurrences"]["arche.yoneda.input"]["role"] == "original-practice"


def test_smith_asks_for_one_representing_set_and_the_extension_asks_for_them_all():
    smith = read("source.py", "x.cat.yoneda.point")
    prompt = smith["occurrences"]["S.p373-376.q01"]
    assert prompt["role"] == "prompt" and prompt["pdf"] == [376, 376]
    assert prompt["printed"] == [358, 358] and prompt["y"] == 315.7
    supplied = smith["occurrences"]["S.p373-376.q01.answer"]
    assert supplied["role"] == "supplied-answer"
    assert supplied["pairing"]["prompt"] == "S.p373-376.q01"
    assert read("source.py", "cat.yoneda.forced.proof")["appearances"] == ["arche.yoneda.all.answer"]
    assert read("source.py", "cat.yoneda.adequate.witness")["appearances"] == ["arche.yoneda.failure"]


def test_find_the_two_chases_and_the_practice_without_closing_a_passage():
    for block, group, unit, tasks, checks in (
        ("S.p357-360", "passage_maps", "S.p357-360.pre", [],
         {"hom": "post", "prepend": "pre", "restricted": "restricted"}),
        ("S.p369-372", "passage_maps", "S.p369-372.core", ["input", "palette", "return"],
         {"build": "build", "core": "core", "read": "readBuilt", "recover": "buildRead",
          "repairs": "classify"}),
        ("S.p373-376", "informal", "S.p373-376.q01", ["point", "all"],
         {"singleton": "represent", "forced": "forced"}),
    ):
        data = read("work.py", "coverage", "--edition", "S", "--passage", block, "--unit", block)
        parts = data["detail"][group][unit]["parts"]
        for task in tasks:
            assert parts[task]["solutions"] == [f"x.cat.yoneda.{task}.solution"]
        for proof, declaration in checks.items():
            entry = data["formal"]["checks"][f"cat.yoneda.{proof}.proof"]
            assert entry["declaration"] == "Arche.Yoneda." + declaration
            assert entry["test"] == "tests/yoneda.lean"
            assert entry["status"] == "scope-limited"
        assert data["release"]["completed"] == 0


def test_representation_supplies_a_natural_decoder_for_the_identity_chase():
    key = "cat.yoneda.representation"
    definition = read("source.py", key)["atoms"][key]["body"]
    assert "natural transformations" in definition
    for direction in ("p ∶ F ⇒ H_S", "q ∶ H_S ⇒ F", "q_X ∘ p_X = id", "p_X ∘ q_X = id"):
        assert direction in definition
