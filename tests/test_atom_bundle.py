import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import atom_bundle  # noqa: E402

HEAD = "a.b.proof proof\ntitle: T\ngist: G.\nstep: One\n\n*The argument*\n\n"


def output(body):
    return atom_bundle.parse(HEAD + body, "c", "docs/x.md")["steps"][0]["output"]


def test_output_is_the_first_sentence():
    assert output("*Step 1.* We have $x=1.5$. This is clear.") == "We have $x=1.5$."


def test_output_includes_the_formula_the_sentence_runs_into():
    assert output("*Step 1.* For all $x$ we have\n$$x^2\n\\ge0.$$\nThis is clear.") == \
        "For all $x$ we have $x^2 \\ge0$."


def test_output_ignores_a_formula_after_a_full_sentence():
    assert output("*Step 1.* The claim holds.\n$$x=x.$$") == "The claim holds."
