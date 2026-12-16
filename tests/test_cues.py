"""Identify the Set restrictions separately from Smith's categorical results."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_triangles_and_the_classifier_back_to_smith():
    equivalence = read("cat.cues.equivalent")
    assert equivalence["passage"] == "S.p216-219"
    assert equivalence["occurrences"]["S.p216-219.triangles"]["label"] == "Definition 92"
    assert read("cat.cues.inverses")["appearances"] == ["S.p216-219.inverse"]
    pb = read("cat.cues.classifier")
    assert pb["assignment"] == "M022"
    loc = pb["occurrences"]["S.p224-227.classifier"]
    assert loc["pdf"] == [225, 226] and loc["printed"] == [207, 208]
    assert read("cat.cues.stamp.witness")["appearances"] == ["arche.cues.printer.answer"]
    assert read("cat.cues.same")["appearances"] == ["S.p224-227.same"]
    assert read("cat.cues.same.proof")["appearances"] == ["arche.cues.square.answer"]


def test_trace_membership_and_the_unpublished_programme_separately():
    power = read("cat.cues.power")
    assert power["passage"] == "S.p236-239"
    assert power["occurrences"]["S.p236-239.power"]["label"] == "Definition 99"
    assert power["occurrences"]["S.p236-239.entry"]["pdf"] == [237, 238]
    assert read("cat.cues.show.solution")["appearances"] == ["arche.cues.programme.answer"]
