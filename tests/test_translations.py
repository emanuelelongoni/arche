"""tools/translations.py: what goes in comes out, and each kind of damage is found."""
import pathlib
import re
import sys

import pytest
import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import translations  # noqa: E402

READING = """---
id: dev.example
title: A small example
---

The number $x = 2.5$ is [half of five](/read/five).[^why]

[^why]: Since $2 \\cdot 2.5 = 5$.

$$a + b$$

:::atom some.atom | The box
Every prime is a number, as you know.
:::

- one point here
- another point there
"""

ITALIAN = """language: it

@ 1
Un piccolo esempio
@ 2
Il numero $x = 2{,}5$ è [la metà di cinque](/read/five).[^why]
@ 3
[^why]: Perché $2 \\cdot 2{,}5 = 5$.
@ 4
Il riquadro
@ 5
Ogni primo è un numero, come sai.
@ 6
- un punto qui
- un altro punto là
"""

STORY = """export default function Story() {
  return (
    <Day
      title="A story"
      lead="It begins."
    >
      <p>She said <i>two</i> words.</p>
    </Day>
  );
}
"""


def glossary():
    return yaml.safe_load(translations.GLOSSARY.read_text(encoding="utf-8"))


def errors(text, name="x.md", source=READING):
    return [message for _, _, message in translations.check(name, source, text, glossary())[0]]


def test_a_faithful_translation_passes():
    assert translations.check("x.md", READING, ITALIAN, glossary()) == ([], [])


def test_build_keeps_everything_that_is_not_translated():
    built = translations.build("x.md", READING, ITALIAN)
    assert "title: Un piccolo esempio" in built and ":::atom some.atom | Il riquadro" in built and "$$a + b$$" in built


@pytest.mark.parametrize("path", [*sorted((ROOT / "library/guides").glob("*.md")),
                                  *sorted((ROOT / "web/components/days/stories").glob("*.tsx"))], ids=lambda p: p.name)
def test_the_english_put_back_is_the_source(path):
    text = path.read_text(encoding="utf-8")
    english = translations.pieces(path.name, text)
    file = "language: en\n\n" + "\n".join(f"@ {mark}\n{piece}" for mark, piece in english.items())
    assert english and translations.build(path.name, text, file) == text


@pytest.mark.parametrize("before, after, word", [
    ("$2 \\cdot 2{,}5 = 5$", "$2 \\cdot 2{,}5 = 6$", "formulas"),
    ("(/read/five)", "(/read/six)", "links"),
    (".[^why]", ".", "notes and figures"),
    ("è [la", "è la", "without its partner"),
    ("- un altro punto là", "un altro punto là", "points of a list"),
    ("Ogni primo è un numero, come sai.", "Every prime is a number, as you know.", "still in English"),
    ("Ogni primo è un numero, come sai.", "", "not translated"),
])
def test_damage_is_an_error(before, after, word):
    assert before in ITALIAN
    found = errors(ITALIAN.replace(before, after))
    assert any(word in message for message in found)


def test_a_change_of_the_english_names_that_paragraph_only():
    english = translations.pieces("x.md", READING)
    language, pieces = translations.read(ITALIAN)
    stamped = f"language: {language}\n\n" + "\n".join(
        f"@ {mark}\n{piece}" for mark, piece in translations.by_mark(english, pieces).items())
    assert errors(stamped) == []
    found = errors(stamped, source=READING.replace("as you know", "as we know"))
    assert len(found) == 2 and "changed since" in found[0] and "belongs to no English piece" in found[1]


def test_the_glossary_is_asked():
    warnings = translations.check("x.md", READING, ITALIAN.replace("Ogni primo", "Ogni cosa"), glossary())[1]
    assert [message for _, _, message in warnings] == ["glossary: “prime number” is “numero primo”"]


def test_a_quote_would_break_a_story():
    text = "language: it\n\n@ 1\nUna storia\n@ 2\nComincia.\n@ 3\nDisse <i>due</i> parole."
    assert errors(text, "x.tsx", STORY) == []
    assert any("break the code" in message for message in errors(text.replace("Comincia.", 'Comincia "qui".'), "x.tsx", STORY))


def test_the_glossary_is_well_formed():
    for term in glossary()["terms"]:
        re.compile(term["find"])
        for language in ("it", "ar", "sw"):
            form = term[language]
            assert form["source"] in ("Wikipedia", "New York", "Wikipedia and New York", "none")
            accept = form.get("accept") or re.escape(form["use"])
            assert re.search(accept, translations.strip_vowels(form["use"]), re.IGNORECASE), (term["en"], language)
