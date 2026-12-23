import sys
from pathlib import Path

import pytest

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


def test_bundle_check_finds_unknown_ids_and_titles(tmp_path, capsys):
    p = tmp_path / "b.txt"
    p.write_text("@@ a.b.c statement\ntitle: A title.\ngist: G.\nneed: no.such.atom ; read ; Know it.\n\nLet $x$.\n")
    assert atom_bundle.check(p) == 1
    out = capsys.readouterr().out
    assert "unknown ID no.such.atom" in out and "full stop" in out
