"""No text of the library holds a character that nobody can see, such as the form feed of a lost backslash."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from unseen import LIB, unseen


def test_a_backslash_that_is_not_doubled_is_found():
    # The first two stood in drills until 28 December 2026.
    for text in (r'a: "$[\frac12]$"', r'a: "$\\lbrace 2 \rbrace$"', r'- "$\to$"', r'a: {b: ["$\beta$"]}', r'a: "$\alpha$"', r'"\varphi": 1'):
        assert len(unseen("a.yaml", text)) == 1, text
    assert len(unseen("a.json", r'{"a": ["\frac12"]}')) == 1
    assert len(unseen("a.md", '---\ntitle: "$\\frac12$"\n---\nText\n')) == 1
    assert len(unseen("a.md", "a tab\there")) == 1


def test_ordinary_text_passes():
    for text in (r'a: "$\\frac12$ and $\\\\rbrace$"', r"a: $\frac12$", r"a: '$\rbrace$'", "a: >-\n  $\\to$\n  b\n", r'a: "one\ntwo \u00e9"'):
        assert unseen("a.yaml", text) == [], text
    assert unseen("a.json", r'{"a": "\\frac12"}') == []
    assert unseen("a.md", "---\ntitle: $\\frac12$\n---\n$\\to$\n") == []


def test_the_library_has_none():
    for path in LIB.rglob("*"):
        if path.suffix in (".yaml", ".json", ".md"):
            assert unseen(path.name, path.read_bytes().decode("utf-8")) == []
