"""Keep Roman's two demands, answer and Archē repairs distinct."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_both_readings_of_the_converse_and_their_limits():
    report = read("R.x2.25.answer")
    assert report["unit"] == "R.x2.25"
    assert report["passage"] == "R.p066-069"
    prompt = report["occurrences"]["R.x2.25"]
    answer = report["occurrences"]["R.x2.25.answer"]
    assert prompt["pdf"] == answer["pdf"] == [69, 69]
    assert prompt["printed"] == answer["printed"] == [58, 58]
    assert prompt["y"] == 470.4 and answer["y"] == 595.9
    assert "intact" in prompt["parts"]
    assert "two-sided" in prompt["parts"]
    assert "additive" in answer["parts"]
    assert "criterion" not in answer["parts"]
    assert read("ring.split.two-sided.witness")["appearances"] == ["arche.split.matrix"]
    assert read("ring.split.criterion.proof")["appearances"] == ["arche.split.repair"]


def test_additive_inverse_maps_are_an_extension_of_the_printed_calculation():
    answer = read("R.x2.25.answer")["occurrences"]["R.x2.25.answer"]
    assert answer["pairing"]["prompt"] == "R.x2.25"
    assert "coordinates" not in answer["parts"]
    assert read("ring.split.coordinates")["appearances"] == ["arche.split.back"]
    assert read("ring.split.additive")["appearances"] == ["R.x2.25.answer", "arche.split.back"]


def test_the_stronger_exercise_stays_disputed_alongside_scoped_proofs():
    report = run_tool("work.py", "coverage", "--edition", "R", "--unit", "R.x2.25",
                      "--part", "intact")
    assert report.returncode == 0, report.stderr + report.stdout
    record = json.loads(report.stdout)
    assert record["detail"]["status"] == "disputed"
    assert record["detail"]["solutions"] == ["x.ring.split.roman.solution"]
    checks = record["formal"]["checks"]
    for part, declaration in [
        ("outward", "splitOne"), ("endpoints", "endpoints"), ("additive", "additive"),
        ("coordinates", "coordinates"), ("criterion", "criterion"), ("product", "ringProduct"),
        ("test", "separateIff"),
    ]:
        proof = checks[f"ring.split.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.RingSplitting.{declaration}"
        assert proof["test"] == "tests/ring_splitting.lean"
