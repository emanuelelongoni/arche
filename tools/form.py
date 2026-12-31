#!/usr/bin/env python3
"""Check that every mark in the readings, the pages of atoms and the guides is one that the site knows.

    python3 tools/form.py                  # library/developments, library/pages and library/guides
    python3 tools/form.py <file.md> ...    # these files

Each fault is printed with its file and line. The marks are explained in library/developments/README.md.
The site reads them in web/lib/form.ts; tests/fixtures/form/examples.json holds examples that both must read alike,
so a new mark goes into both programs and into the examples.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FOLDERS = ("developments", "pages", "guides")

ONE = re.compile(r"^::(atom|problem|check|proofs|drills)\s+(\S+)\s*$")
LIVE = re.compile(r"^::live\s+([A-Za-z0-9_-]+(?:/[A-Za-z0-9_-]+)?)((?:\s+[A-Za-z0-9_-]+=\S+)*)\s*$")
BENCH = re.compile(r"^::bench\s+(\S+)(\s+carry)?\s*$")
WORLDS = re.compile(r"^::worlds\s+(statement|proof)\s*$")
PLACE = re.compile(r"^::(neighbours|techniques)\s*$")
BOX = re.compile(r"^:::(atom|pause|note|write|recall|claim|live|figure|aloud)(?:\s+([^\s|]+))?(?:\s+(line|short|proof))?(?:\s*\|\s*(.+?))?\s*$")
# What opens a part of a box. `+++ another hint` stands in one text, and the site takes it for a part of the answer.
PART = re.compile(r"^\+\+\+(?: hint| another hint)?$")
PARTS = {"pause": re.compile(r"^\+\+\+$"), "claim": re.compile(r"^\+\+\+$")}
NONE = re.compile(r"(?!)")
NAMELESS = {"pause", "note", "aloud"}
NOTE = re.compile(r"^\[\^[A-Za-z0-9_-]+\]:\s*[\s\S]*?(?=\n\s*\n(?! {2})|\Z)", re.M)
FRONT = re.compile(r"\A---\n.*?\n---\n", re.S)


def line_item(line):
    if m := ONE.match(line):
        return f"{m[1]} {m[2]}"
    if m := PLACE.match(line):
        return m[1]
    if m := LIVE.match(line):
        return f"live {m[1]}"
    if m := BENCH.match(line):
        return f"bench {m[1]}"
    if WORLDS.match(line):
        return "worlds"
    return None


def read(source):
    """The items of a text in their order, as "type name", and its faults as (line, words)."""
    # A note leaves its lines behind, empty, for the count of lines; they are no words of the text.
    gone, faults = set(), []

    def leave(m):
        first = source.count("\n", 0, m.start()) + 1
        for i, line in enumerate(m[0][m[0].index(":") + 1:].split("\n")):
            if re.match(r"\s*::", line):
                faults.append((first + i, f"{line.strip()} stands in a note, which can hold no mark"))
        gone.update(range(first + 1, first + m[0].count("\n") + 1))
        return "\n" * m[0].count("\n")

    lines = [(n, line) for n, line in enumerate(NOTE.sub(leave, source).split("\n"), 1) if n not in gone]
    items, prose, strange, i = [], False, 0, 0

    def put(item):
        nonlocal prose
        if prose:
            items.append("prose")
            prose = False
        if item:
            items.append(item)

    while i < len(lines):
        n, line = lines[i]
        i += 1
        if m := BOX.match(line):
            kind, name = m[1], m[2] or ""
            if not name and kind not in NAMELESS:
                faults.append((n, f":::{kind} needs a name"))
            while i < len(lines) and lines[i][1].strip() != ":::":
                if lines[i][1].startswith("+++") and not (PART if kind == "write" else PARTS.get(kind, NONE)).match(lines[i][1]):
                    faults.append((lines[i][0], f"“{lines[i][1]}” opens no part of the box of line {n}"))
                if lines[i][1].startswith("::"):
                    faults.append((lines[i][0], f"{lines[i][1].strip()} stands inside the box of line {n}, which is not closed before it"))
                i += 1
            if i >= len(lines):
                faults.append((n, f"{line.strip()} is never closed by a line :::"))
            i += 1
            kind = {"atom": "told", "live": "said"}.get(kind, kind)
            put(kind if kind in NAMELESS else f"{kind} {name}".strip())
        elif item := line_item(line):
            put(item)
        elif not line.startswith("::"):
            prose = prose or bool(line.strip())
        elif line.strip() == ":::" and strange:
            strange -= 1
            put(None)
        else:
            strange += bool(re.match(r":::\s*[A-Za-z0-9_]", line))
            faults.append((n, "::: closes a box that was never opened" if line.strip() == ":::"
                           else f"{line.strip()} is no mark that the site knows, or not written as it should be"))
            put("unknown")
    put(None)
    return items, faults


def faults_of(path):
    """The faults of a file, by the lines of the file."""
    text = path.read_text(encoding="utf-8")
    return read(FRONT.sub(lambda m: "\n" * m[0].count("\n"), text, count=1))[1]


def main(names):
    paths = [Path(n) for n in names] or [p for f in FOLDERS for p in sorted((ROOT / "library" / f).glob("*.md")) if p.name != "README.md"]
    count = 0
    for path in paths:
        for line, says in faults_of(path):
            count += 1
            shown = path.resolve()
            print(f"{shown.relative_to(ROOT) if shown.is_relative_to(ROOT) else path}:{line}: {says}")
    print(f"{len(paths)} texts, {count} faults in their marks")
    return 1 if count or not paths else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
