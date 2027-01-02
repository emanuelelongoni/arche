#!/usr/bin/env python3
"""Check what a reading or a page sets before the reader's hands.

    python3 tools/hands.py

The forms are described in library/developments/README.md, "What the reader takes in hand". It checks that
everything named exists, and that a proof on the bench agrees with itself: a line that does not rest on a
condition stands when this condition is taken away. It does not read the mathematics. In the tools it checks
that no drawing is an image for a screen reader while there are points in it to take hold of.
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
ROW = re.compile(r"\$[^$]+\$\s+\|\s+[^$\\]+")


def strings(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, (list, dict)):
        for y in x.values() if isinstance(x, dict) else x:
            yield from strings(y)


def dollars(x):
    return [f"odd number of dollar signs: {t[:60]}" for t in strings(x) if t.count("$") % 2]


def rests(lines, n):
    """All that line n rests on, through the lines before it."""
    out = set()
    for used in lines[n - 1]["uses"]:
        out |= {used} | (rests(lines, used) if isinstance(used, int) else set())
    return out


def bench(b):
    bad = dollars(b)
    names = [c["id"] for c in b["conditions"]]
    lines, all_lines = b["lines"], set(range(1, len(b["lines"]) + 1))
    for n, line in enumerate(lines, 1):
        bad += [f"line {n} uses {u}, which is no condition and no earlier line" for u in line["uses"]
                if u not in names and not (isinstance(u, int) and 1 <= u < n)]
    if bad:
        return bad
    if set(b["without"]) != set(names):
        bad.append("`without` must speak of each condition, and of nothing else")
    for name in names:
        w = b["without"].get(name) or {}
        bad += [f"{name}: `{k}` is missing" for k in ("instead", "stands", "why", "example") if k not in w]
        stands = set(w.get("stands", []))
        lost = [n for n in all_lines if name not in rests(lines, n) and n not in stands]
        bad += [f"{name}: line {n} does not rest on it, so it stands" for n in lost]
        if not all_lines - stands:
            bad.append(f"{name}: no line falls, so the proof does not need it")
        if stands and not w.get("still"):
            bad.append(f"{name}: `still` must say why some lines stand")
    return bad


def worlds(w):
    bad = dollars(w)
    if len(w["worlds"]) < 2:
        bad.append("one world is no comparison")
    return bad + [f"{x['name']}: {len(x['proof'])} steps, and {len(w['steps'])} are named"
                  for x in w["worlds"] if len(x["proof"]) != len(w["steps"])]


def again(questions, body, page=False):
    heads = re.findall(r"^## (.+?)\s*$", body, re.M) + ["The statement"] * page
    bad = dollars(questions) + [f"no part is called {q['part']}" for q in questions if q["part"] not in heads]
    if len({q["part"] for q in questions}) != len(questions):
        bad.append("two questions for one part")
    return bad


def check(path, root=ROOT):
    """The faults of one reading or page, as sentences."""
    body, bad, here = path.read_text(encoding="utf-8"), [], path.with_suffix("")
    load = lambda p: yaml.safe_load(p.read_text(encoding="utf-8"))  # noqa: E731
    for atom, how in re.findall(r"^::bench\s+(\S+)[ \t]*(\S*)[ \t]*$", body, re.M):
        if how not in ("", "carry"):
            bad.append(f"::bench knows `carry`, not `{how}`")
        if not (root / f"library/pages/{atom}.bench.yaml").is_file():
            bad.append(f"no proof of {atom} on the bench")
    bad += [f"no tool web/components/study/hands/{name}.tsx" for name in re.findall(r"^:::?live\s+(\S+/\S+)", body, re.M)
            if not (root / f"web/components/study/hands/{name}.tsx").is_file()]
    if raised := re.search(r"\A---\n(?:.*\n)*?raised:(.*)\n", body.split("\n---\n")[0] + "\n"):
        if not re.fullmatch(r"20\d\d-\d\d-\d\d", raised[1].strip()):
            bad.append("`raised` is the day on which the reading was finished, as 2026-12-27")
        if not (here / "again.yaml").is_file():
            bad.append("a raised reading has an again.yaml")
    if said := re.search(r"^mathematics-changed:(.*)$", body.split("\n---\n")[0], re.M):
        claims = here / "mathematics.yaml"
        if said[1].strip() not in ("yes", "no"):
            bad.append("`mathematics-changed` is yes or no")
        elif said[1].strip() == "no" and claims.is_file() and re.search(r"^ *status: open$", claims.read_text(encoding="utf-8"), re.M):
            bad.append("`mathematics-changed: no`, and there is a claim without a certificate")
    shown = re.findall(r"^::worlds\s+(\S+)", body, re.M)
    if bool(shown) != (here / "worlds.yaml").is_file() or set(shown) - {"statement", "proof"}:
        bad.append("::worlds statement or ::worlds proof belongs to a worlds.yaml, and the other way round")
    if (here / "worlds.yaml").is_file():
        bad += [f"worlds: {f}" for f in worlds(load(here / "worlds.yaml"))]
    if (here / "again.yaml").is_file():
        bad += [f"again: {f}" for f in again(load(here / "again.yaml"), body)]
    if (own := path.with_suffix(".again.yaml")).is_file():
        bad += [f"again: {f}" for f in again(load(own), body, page=True)]
    rows = [r for b in re.findall(r"^:::aloud\s*\n(.*?)^:::\s*$", body, re.M | re.S) for r in b.split("\n") if r.strip()]
    if len(rows) > 3:
        bad.append(f"aloud: {len(rows)} rows, and at most three signs of a text need one")
    for block in re.findall(r"^:::aloud\s*\n(.*?)^:::\s*$", body, re.M | re.S):
        bad += [f"aloud: needs `$sign$ | words`, the words without signs: {row}" for row in block.split("\n")
                if row.strip() and not ROW.fullmatch(row.strip())]
    return bad


def tag_end(code, at):
    """Where the tag that begins at `at` ends: a `>` inside braces or a string does not end it."""
    depth, quote = 0, ""
    for i in range(at, len(code)):
        c = code[i]
        if quote:
            quote = "" if c == quote else quote
        elif not depth and c in "\"'":
            quote = c
        elif c in "{}":
            depth += 1 if c == "{" else -1
        elif c == ">" and not depth:
            return i + 1
    return len(code)


def hidden(code):
    """The lines with an element of role img that holds something to take hold of: a screen reader may pass over it."""
    lines = []
    for tag in re.finditer(r"<([a-z]+)\b", code):
        end, name = tag_end(code, tag.start()), tag[1]
        opening = code[tag.start():end]
        if not re.search(r"""\brole=["']img["']""", opening) or opening.endswith("/>"):
            continue
        depth, close = 1, len(code)
        for t in re.finditer(rf"<(/?){name}\b", code[end:]):
            if t[1]:
                depth -= 1
            elif not code[end + t.start():tag_end(code, end + t.start())].endswith("/>"):
                depth += 1
            if not depth:
                close = end + t.start()
                break
        inside, ref = code[end:close], re.search(r"\bref=\{(\w+)\}", opening)
        # A drawing whose ref is handed on has something to take hold of, even where a function outside it
        # writes the Grip, or whoever uses the drawing gives its ref and puts the points in.
        if re.search(r"<(?:Grip|Scrub|button|a|input)\b|role=\"slider\"|tabIndex=", inside) or ref and re.search(rf"\bsvg=\{{{ref[1]}\}}|\b{ref[1]}\??: (?:React\.)?RefObject\b", code):
            lines.append(code.count("\n", 0, tag.start()) + 1)
    return lines


def main():
    folders = [ROOT / "library/developments", ROOT / "library/pages"]
    texts = sorted(p for f in folders for p in f.glob("*.md") if p.name != "README.md")
    faults = [f"{p.stem}: {f}" for p in texts for f in check(p)]
    benches = sorted((ROOT / "library/pages").glob("*.bench.yaml"))
    faults += [f"{p.name}: {f}" for p in benches for f in bench(yaml.safe_load(p.read_text(encoding="utf-8")))]
    tools = sorted((ROOT / "web/components/study/hands").rglob("*.tsx"))
    faults += [f'{p.relative_to(ROOT)}:{line}: role="img" hides the points in it from a screen reader, write role="group"'
               for p in tools for line in hidden(p.read_text(encoding="utf-8"))]
    print("\n".join(faults) or f"{len(texts)} texts, {len(benches)} on the bench, no fault")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
