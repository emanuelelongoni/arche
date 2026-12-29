"""tools/lint_readings.py: a guess that nobody answers is found."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import lint_readings  # noqa: E402

ASKED = ":::write guess line\nHow many?\n:::\n\nText.\n\n"


def back(words):
    return lint_readings.guess(f"{ASKED}:::recall guess\n{words}\n:::\n")


def test_a_guess_must_come_back():
    assert lint_readings.guess("Text.") is None
    assert "never" in lint_readings.guess(ASKED)


def test_it_must_come_back_with_something():
    assert back("This was your guess.") and back("This was your guess about the $19$ others:") and back("")
    assert back("This was your guess, and it was right if you said two.") is None
    text = f"{ASKED}:::recall guess\nThis was your guess:\n:::\n\n"
    assert lint_readings.guess(text + "It is two.") is None
    assert lint_readings.guess(text + "## Next") and lint_readings.guess(text + "::drills one")
    assert back("It is $199$, and $198$ are not enough.") is None
    assert back("This was your guess. The answer is two.") is None
    assert back("This was your guess about $4$. What about $8$?") is None
