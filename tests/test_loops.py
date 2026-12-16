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
