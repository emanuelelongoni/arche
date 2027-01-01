"""tools/mistakes.py: a sign is a wrong answer that the drill allows, and every mistake can be asked about twice."""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import mistakes  # noqa: E402

KNOWN = {
    "r/many": {"form": "choice", "options": ["a", "b", "c"], "many": True, "answer": [0, 2]},
    "r/one": {"form": "choice", "options": ["a", "b"], "answer": 0},
    "r/yes": {"form": "yesno", "answer": True},
    "r/numbers": {"form": "numbers", "rows": ["x", "y"], "answer": [4, 6]},
    "r/make": {"form": "make", "answer": None},
}


@pytest.mark.parametrize("drill, sign, good", [
    ("r/many", [1], True), ("r/many", [1, 2], False), ("r/many", [3], False), ("r/many", [], False),
    ("r/many", {"exactly": [2]}, True), ("r/many", {"exactly": [2, 0]}, False), ("r/many", {"only": [2]}, False),
    ("r/one", [1], True), ("r/one", [0], False), ("r/one", [True], False),
    ("r/yes", False, True), ("r/yes", True, False), ("r/yes", [1], False),
    ("r/numbers", {1: 2}, True), ("r/numbers", {1: 6}, False), ("r/numbers", {2: 1}, False), ("r/numbers", {}, False),
    ("r/make", [0], False),
])
def test_signs(drill, sign, good):
    assert (mistakes.sign_error(KNOWN[drill], sign) is None) == good


def test_a_mistake_needs_what_its_page_uses():
    good = {"id": "m", "says": "-", "signs": {"r/one": [1], "r/yes": False}, "ask": ["r/one", "r/yes"], "earlier": ["r", "s"]}
    check = lambda **change: mistakes.errors([{**good, **change}], KNOWN, {"r", "s"})  # noqa: E731
    assert check() == []
    assert check(ask=["r/one"])
    assert check(ask=["r/one", "r/many"])
    assert check(earlier=[])
    assert check(later=["r/yes"]) == []
    assert check(later=["r/numbers"])
    assert check(earlier=["r", "t"])
    assert check(signs={**good["signs"], "r/none": [0]})
    assert mistakes.errors([good, good], KNOWN, {"r", "s"})
