"""tools/begun.py: what an open pull request has begun is found, and what is only near is not called begun."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import begun  # noqa: E402

PATCH = """@@ -0,0 +1,9 @@
+---
+id: dev.ana.contract.inverse-function.arm-and-elbow
+title: What does an invertible derivative give?
+commission: the reading "what-invertible-derivative-give" of the inquiry "implicit" in docs/proposals/levels
+---
+
+Text."""
ENTRY = {"id": "what-invertible-derivative-give", "atoms": ["ana.contract.inverse-function"]}


def text(**changed):
    return {"id": "dev.ana.contract.inverse-function.arm-and-elbow", "pull": 1, **begun.head(PATCH), **changed}


def test_the_first_lines_of_a_patch_say_what_it_is():
    assert begun.head(PATCH) == {"title": "What does an invertible derivative give?",
                                 "entry": "what-invertible-derivative-give", "inquiry": "implicit"}
    assert begun.head("") == {"title": "", "entry": None, "inquiry": None}


def kinds(found, question="What does an invertible derivative give?"):
    return [kind for kind, _ in begun.compare(ENTRY, "implicit", question, found)]


def test_begun_by_name_or_by_question():
    assert kinds([text(title="Another title")]) == ["begun"]
    assert kinds([text(entry=None, inquiry=None)]) == ["begun"]


def test_the_same_atom_is_only_near():
    assert kinds([text(entry=None, inquiry=None, title="How is a map undone?")]) == ["near"]
    assert kinds([text(id="dev.top.a.b.c", entry="x", inquiry="y", title="What is a knot?")]) == []
