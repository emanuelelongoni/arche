import subprocess
import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import atom_bundle  # noqa: E402
import lean_accept  # noqa: E402


def test_forbidden_words_are_found_outside_comments_only():
    assert lean_accept.forbidden_words("theorem a : 1 = 1 := by sorry") == ["sorry"]
    assert lean_accept.forbidden_words("-- no sorry here\n/- an axiom -/\ntheorem a : 1 = 1 := rfl") == []
    assert lean_accept.forbidden_words("theorem admits : 1 = 1 := rfl") == []


def test_a_list_needs_four_fields(tmp_path):
    p = tmp_path / "a.txt"
    p.write_text("a.b.proof | lean/Arche/X.lean | Arche.X.t\n")
    with pytest.raises(SystemExit):
        lean_accept.rows([p])


def test_unknown_atom_and_missing_file_are_rejected():
    bad = lean_accept.problems([["no.such.atom", "lean/Arche/Lessons/None.lean", "Arche.t", "x"]])
    assert bad == ["no atom no.such.atom", "no file lean/Arche/Lessons/None.lean"]


def test_a_question_too_large_for_one_process_is_halved_and_every_item_is_asked():
    asked = []

    def ask(some):
        asked.append(some)
        full = len(some) > 2
        return subprocess.CompletedProcess([], int(full), "reached its memory mapping limit" if full else "good", None)

    answers = lean_accept.in_parts(ask, [1, 2, 3, 4, 5])
    assert [part for part in asked if len(part) < 3] == [[1, 2], [3], [4, 5]]
    assert [answer.returncode for answer in answers] == [0, 0, 0]


def test_any_other_fault_is_not_asked_again():
    fault = subprocess.CompletedProcess([], 1, "unknown identifier", "")
    assert lean_accept.in_parts(lambda some: fault, [1, 2]) == [fault]


def test_bundle_check_finds_unknown_ids_and_titles(tmp_path, capsys):
    p = tmp_path / "b.txt"
    p.write_text("@@ a.b.c statement\ntitle: A title.\ngist: G.\nneed: no.such.atom ; read ; Know it.\n\nLet $x$.\n")
    assert atom_bundle.check(p) == 1
    out = capsys.readouterr().out
    assert "unknown ID no.such.atom" in out and "full stop" in out


def test_the_certificate_of_a_claim_is_entered_and_nothing_else_changes():
    text = ("- id: a\n  lean:\n    status: open\n    scope: To be\n      written.\n  after: x\n"
            "- id: b\n  lean:\n    status: open\n")
    new = lean_accept.enter(text, "a", "p.lean", "P.a", 'All of "it": yes.')
    assert new.endswith("  after: x\n- id: b\n  lean:\n    status: open\n")
    assert yaml.safe_load(new)[0]["lean"] == {"status": "certified", "path": "p.lean", "declaration": "P.a",
                                             "scope": 'All of "it": yes.'}
    with pytest.raises(SystemExit):
        lean_accept.enter(text, "c", "p", "P", "s")
