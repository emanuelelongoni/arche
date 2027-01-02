"""tools/requires.py: what has no list, leads back to itself or names something that is not there."""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import requires  # noqa: E402


def atom(*needs, **more):
    return dict(kind="statement", requires=[dict(atom=n, capability="read", reason="So.") for n in needs], **more)


def test_an_entry_without_a_list_is_named_and_an_empty_list_is_not():
    faults = requires.entries({"a": atom(), "b": {"kind": "definition"}})
    assert len(faults) == 1 and faults[0].startswith("b: says nothing")


def test_a_circle_through_the_only_proof_is_found():
    atoms = {"a": atom("b"), "b": atom(), "b.proof": atom("a", "b", proves="b"), "c": atom("a"), "d": atom()}
    assert set(requires.out_of_reach(atoms)) == {"a", "b", "b.proof", "c"}


def test_another_proof_goes_round_a_circle():
    atoms = {"a": atom("b"), "b": atom(), "b.proof-1": atom("a", proves="b"), "b.proof-2": atom(proves="b"), "c": atom("a")}
    assert requires.out_of_reach(atoms) == {}
    assert requires.by_another_proof(atoms) == ["b"]


def text(root, **lists):
    files = {"library/requires/known.yaml": "angles: Angles\n", "library/treatises/halves.md": "---\ntitle: x\n---\n\n## One half\n",
             "library/developments/dev.x.md": "", **lists}
    for name, body in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(body, encoding="utf-8")
    return requires.levels({"a": atom()}, root)


PLACE = "library/requires/treatise/halves.yaml"


def test_a_text_needs_its_file(tmp_path):
    assert text(tmp_path) == [f"{PLACE} is missing: what does this text rest on?"]


def test_an_empty_and_a_full_list_pass(tmp_path):
    assert text(tmp_path, **{PLACE: "[]\n"}) == []
    assert text(tmp_path, **{PLACE: "- reading: dev.x\n  from: One half\n  reason: So.\n- atom: a\n  light: true\n  reason: So.\n"
                                    "- known: angles\n  reason: So.\n"}) == []


@pytest.mark.parametrize("row, said", [
    ("- atom: b\n  reason: So.\n", "no entry b"),
    ("- reading: dev.y\n  reason: So.\n", "no written reading"),
    ("- known: magic\n  reason: So.\n", "known.yaml"),
    ("- atom: a\n", "has not the form"),
    ("- atom: a\n  from: Two halves\n  reason: So.\n", "no chapter"),
    ("- atom: a\n  reason: So.\n- atom: a\n  reason: So.\n", "listed twice"),
])
def test_a_wrong_row_is_named(tmp_path, row, said):
    faults = text(tmp_path, **{PLACE: row})
    assert len(faults) == 1 and said in faults[0]


def test_a_list_may_come_before_its_text(tmp_path):
    assert text(tmp_path, **{PLACE: "[]\n", "library/requires/inquiry/later.yaml": "- atom: a\n  from: Any\n  reason: So.\n"}) == []
