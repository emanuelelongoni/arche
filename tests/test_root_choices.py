"""The source reader distinguishes Roman's theorem from its two test fields."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_simple_step_crosses_the_page_and_keeps_the_ring_law_supplement_separate():
    report = read("F.p065-068.choices")
    assert report["assignment"] == "M043"
    theorem = report["occurrences"]["F.p065-068.unique"]
    assert theorem["pdf"] == [66, 67]
    assert theorem["printed"] == [68, 69]
    assert report["occurrences"]["F.p065-068.rule"]["y"] == 399.7
    assert "F.p065-068.unique" in read("fld.choices.unique")["appearances"]
    assert read("fld.choices.product.proof")["appearances"] == ["arche.choices.extension"]
    assert report["successors"]["count.proof"] == "fld.choices.count.proof"


def test_repeated_root_is_our_witness_and_keeps_the_counting_question_intact():
    report = read("fld.choices.shortcut.witness")
    assert report["appearances"] == ["arche.choices.square.answer"]
    assert report["atoms"]["fld.choices.shortcut"]["kind"] == "refuted-claim"
    assert report["occurrences"]["F.p081-083.pure"]["pdf"] == [82, 82]
    for key in ["cube", "maps", "square", "return"]:
        prompt = read(f"x.fld.choices.{key}")
        assert prompt["occurrences"][f"arche.choices.{key}"]["role"] == "original-practice"
        answer = "arche.choices.extension" if key == "maps" else f"arche.choices.{key}.answer"
        assert read(f"x.fld.choices.{key}.solution")["appearances"] == [answer]
        assert report["occurrences"][answer]["role"] == "independent-solution"
