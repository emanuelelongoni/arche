"""What the desk says about Astra's reviews of a text that is online (tools/desk/verify.py)."""
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1] / "tools" / "desk"), str(Path(__file__).resolve().parents[1] / "tools")]
import verify  # noqa: E402

UNIT = "reading:x"


def at(n):
    return f"https://github.com/a/b/issues/1#issuecomment-{n}"


def state(mark, read, seen=None, more=None):
    rows = {UNIT: {"marks": {UNIT: mark, **(more or {})}}}
    done = verify.reads(read)
    verify.judge(rows, "sha", seen or {}, done, {r["unit"]: r["url"] for r in read}, {})
    return rows[UNIT]["astra"]


def faults(mark, n):
    return {UNIT: {"settled": False, "marks": {UNIT: mark}, "url": at(n), "sha": "s", "tools": []}}


def test_the_last_review_of_a_wording_counts():
    read = {"unit": UNIT, "text": "m0", "url": at(100)}
    assert state("m0", [read]) == "settled"
    assert state("m0", [read], faults("m0", 200)) == "known"
    assert state("m0", [read], faults("m0", 50)) == "settled"


def test_a_note_that_the_mathematics_is_the_same_is_no_review():
    read = [{"unit": UNIT, "text": "m0", "url": at(100)}, {"unit": UNIT, "text": "m1", "was": "m0", "url": at(300)}]
    assert state("m1", read) == "settled"
    assert state("m1", read, faults("m0", 200)) == "talk"


def test_a_known_fault_is_not_hidden_by_drills_that_nobody_read():
    assert state("m0", [], faults("m0", 200), {"drills:x": "d0"}) in ("known", "talk")


def test_a_claim_without_a_theorem_counts_and_a_trust_mark_does_not():
    text = '[{"mark": "a", "theorems": ["X"]}, {"mark": "b", "theorems": [], "missing": "No certificate yet."}, {"mark": "T2", "theorems": []}]'
    assert verify.certificates("library/arcs/certificates/x.json", text) == (1, 1)
