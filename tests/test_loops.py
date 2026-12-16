"""Follow a cited theorem and an original problem through the public catalogue."""
import json

from conftest import run_tool


def read(*args):
    result = run_tool("source.py", *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_cover_hypothesis_separately_from_the_counterexample():
    result = read("top.loops.pointed")
    quoted = result["occurrences"]["B.p138-141.pointed"]
    assert quoted["printed"] == [140, 140]
    assert quoted["pdf"] == [139, 139]
    assert result["appearances"] == ["B.p138-141.pointed"]
    assert read("top.loops.connected.witness")["appearances"] == [
        "B.p138-141.cuts", "arche.loops.journey"]
    assert read("x.top.loops.bands")["appearances"] == ["arche.loops.scores"]
    validation = run_tool("validate_atoms.py", "--report")
    assert validation.returncode == 0, validation.stderr + validation.stdout
    assert "top-loops" in validation.stdout


def test_follow_the_conditional_import_and_the_direct_cylinder_calculation():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p138-141")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    assert report["rows"]["B.p138-141"]["source"] == "partial"
    checks = report["formal"]["checks"]
    for part, declaration in [
        ("free", "wedge"), ("tracks.maps", "wedgeMaps"), ("drum.maps", "bandMaps"),
        ("identify", "identify"), ("slide", "RingModel.equiv"),
        ("prediction", "prediction"), ("turn", "journey"),
    ]:
        check = checks[f"top.loops.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == f"Arche.Loops.{declaration}"
        assert check["test"] == "tests/loops.lean"
    assert "PointedVanKampen" in checks["top.loops.free.proof"]["scope"]


def test_trace_the_printed_wedge_result_without_attributing_the_new_scores_or_slides():
    result = read("top.loops.free")
    assert result["appearances"] == ["B.p138-141.wedge", "arche.loops.station"]
    example = result["occurrences"]["B.p138-141.wedge"]
    assert example["label"] == "Example 6.5"
    assert example["pdf"] == [141, 141]
    assert example["printed"] == [142, 142]
    assert example["y"] == 68.9
    assert read("x.top.loops.wedge")["appearances"] == ["arche.loops.scores"]
    assert read("top.loops.tracks.maps.proof")["appearances"] == ["arche.loops.station"]
