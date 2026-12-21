"""The atom validator refuses § where a LaTeX backslash belongs, and leaves real section signs alone."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from validate_atoms import LOST_BACKSLASH


def test_lost_backslashes_are_found():
    # The first five were in pull requests 639 and 644.
    for text in ("$[X]§subseteq P$", "$a+d§ne1$", "$§sum_{i=1}^{n}a^i$", "$t§mapsto D(t)$", "$§mathbb Z$",
                 "$§Gamma$", "$§{0§}$"):
        assert LOST_BACKSLASH.search(text), text


def test_section_signs_pass():
    for text in ("as in §3.1", "revises this in §7.3(c)", "Here §§17.1–2", "see §IV and § 5", "§I", r"$[X]\subseteq P$"):
        assert not LOST_BACKSLASH.search(text), text
