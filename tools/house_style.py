#!/usr/bin/env python3
"""Finds the places in texts that may break a rule of docs/releases/house-style.md, as far as a machine can see them.

    python3 tools/house_style.py library/developments/dev.grp.cosets.product-formula.size.md ...

Lists of words find little: in a trial on 428 readings about eight of a hundred such hits were worth raising. So a hit is a
place to look at, never a fault by itself, and this is no check that a pull request must pass.
"""
import re
import sys
from pathlib import Path

WORDS = {
    "self": r"\b[Tt]his (?:page|reading|atlas|treatise|inquiry|text|arc|chapter|story)\b|\b(?:atlas|treatise|inquiry) has no\b",
    "known": r"\b(?:obviously|clearly|trivially|of course|it is easy to see|simply put)\b",
    "apparatus": r"\bWhat (?:it|this) rests on\b|^\W*Prerequisites\b|\b(?:checked|certified) (?:by|in) Lean\b|\bwritten by (?:an )?AI\b",
    "picture": r"\b(?:[Tt]hink of|[Ii]magine) (?:a|an|the)\b",
    "on-trust": r"\b(?:on trust|without (?:a )?proof|we (?:shall )?not prove)\b",
    "names": r"\bProof [A-D]\b",
}
SHOWN = re.compile(r"^\s*\[\^[^\]]+\]:\s*!\[|^:::figure|^::live|^!\[|\[\[#|^\s*<[A-Z]\w+[^<>]*/>", re.M)


def body(text):
    """The text without its front matter, which readers do not see, but with the blank lines, so that line numbers stay right."""
    head = re.match(r"---\n.*?\n---\n", text, re.S)
    return "\n" * head[0].count("\n") + text[head.end():] if head else text


def places(text):
    """[(line, rule, words around it)]"""
    text = body(text)
    line = lambda at: text.count("\n", 0, at) + 1  # noqa: E731
    out = [(line(m.start()), rule, " ".join(text[max(0, m.start() - 60):m.end() + 60].split()))
           for rule, pattern in WORDS.items() for m in re.finditer(pattern, text, re.M)]
    for m in re.finditer(r"^:::aloud.*?\n(.*?)^:::", text, re.S | re.M):
        rows = [r for r in m[1].splitlines() if r.strip()]
        out.append((line(m.start()), "known", f"“Read it as”, {len(rows)} rows: {'; '.join(rows)[:160]}"))
    if not SHOWN.search(text):
        out.append((1, "picture", "no picture and no tool in the whole text"))
    return sorted(out)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    for name in sys.argv[1:]:
        for at, rule, words in places(Path(name).read_text(encoding="utf-8")):
            print(f"{name}:{at}: {rule}: {words}")
