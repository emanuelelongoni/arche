"""Trace from the chapter to each argument and back via the public catalogue."""
import json

from conftest import run_tool


def source(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_theorem_and_revisit_keep_their_own_arguments():
    direct = source("cat.quotients.comparison.proof-elements")
    assert direct["appearances"] == ["A.p037-040.elements"]
    assert direct["occurrences"]["A.p037-040.elements"]["printed"] == [16, 16]
    revisit = source("cat.quotients.comparison.proof-arrows")
    assert revisit["appearances"] == ["A.p057-060.revisit"]
    assert revisit["occurrences"]["A.p057-060.revisit"]["pdf"] == [58, 58]
    assert revisit["occurrences"]["arche.quotients.image"]["role"] == "independent-solution"
    assert source("A.p057-060.claim")["successors"]["class-law"] == "cat.quotients.class-law"


def test_final_object_exercise_preserves_direction_and_solution_origin():
    prompt = source("A.xI.5.5")
    assert prompt["passage"] == "A.p061-063"
    assert prompt["occurrences"]["A.xI.5.5"]["pdf"] == [61, 61]
    assert prompt["occurrences"]["A.xI.5.5"]["y"] == 300.0
    answer = source("x.cat.quotients.final.solution")
    assert answer["appearances"] == ["arche.quotients.final"]
    assert answer["occurrences"]["arche.quotients.final"]["role"] == "independent-solution"
    assert answer["atoms"]["x.cat.quotients.final"]["kind"] == "problem"
