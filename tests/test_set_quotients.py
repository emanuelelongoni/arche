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


def test_stamp_definitions_keep_their_own_chapter_locations():
    assert source("cat.quotients.maps")["appearances"] == [
        "A.p029-032.function", "A.p029-032.image"]
    for key, section, pdf, print_page, y in (
        ("triangle", "I.2.3", 33, 10, 405.0),
        ("bijection", "I.2.4", 34, 11, 300.6),
    ):
        report = source("cat.quotients." + key)
        assert report["passage"] == "A.p033-036"
        first = report["occurrences"][report["appearances"][0]]
        assert (first["section"], first["pdf"], first["printed"], first["y"]) == (
            section, [pdf, pdf], [print_page, print_page], y)
