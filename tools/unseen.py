"""Refuse characters that nobody can see in the texts of library/.

    python3 tools/unseen.py            # the whole library (tools/check.py)

In a double-quoted YAML or JSON string the backslash of LaTeX has to be doubled. "\\frac12" with one backslash
is a form feed and "rac12", and "\\rbrace" a carriage return and "brace": the file is valid and the formula is
broken. So the strings are looked at after they were read. No text needs a tab either ("\\to" gives one).
A lost "\\n", as in "\\nu", is a line break like any other and is not found here.
"""
import json
import re
import sys
from pathlib import Path

import yaml

LIB = Path(__file__).resolve().parents[1] / "library"
Loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
UNSEEN = re.compile(r"[\x00-\x09\x0b-\x1f\x7f-\x9f\u2028\u2029\ufeff]")
# An escape that can give such a character. Files without one need not be read as YAML or JSON.
ESCAPE = re.compile(r"(?<!\\)(?:\\\\)*\\[0abtvfreNLPxuU\t]")


def strings(value):
    """Every string in a value read from YAML or JSON, keys included."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for key, part in value.items():
            yield from strings(key)
            yield from strings(part)
    elif isinstance(value, list):
        for part in value:
            yield from strings(part)


def unseen(name, text):
    """What is wrong in a file, given its name and its text: one line for each character."""
    values = [text]
    if name.endswith((".yaml", ".json", ".md")) and ESCAPE.search(text):
        if name.endswith(".yaml"):
            values += strings(list(yaml.load_all(text, Loader)))
        elif name.endswith(".json"):
            values += strings(json.loads(text))
        elif front := re.match(r"---\n(.*?)\n---\n", text, re.S):
            values += strings(yaml.load(front[1], Loader))
    return [f"{name}: {hit.group(0)!r} in {value[max(0, hit.start() - 25):hit.end() + 15]!r}: "
            "a backslash that is not doubled?" for value in values for hit in UNSEEN.finditer(value)]


if __name__ == "__main__":
    files = [path for path in sorted(LIB.rglob("*")) if path.suffix in (".yaml", ".json", ".md")]
    found = [line for path in files for line in unseen(path.relative_to(LIB.parent).as_posix(), path.read_bytes().decode("utf-8"))]
    print("\n".join(found) or f"{len(files)} files, no character that cannot be seen")
    sys.exit(1 if found else 0)
