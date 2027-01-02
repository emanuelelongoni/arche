#!/usr/bin/env python3
"""Find what makes a development hard to read on a screen, in the order in which it is read.

    python3 tools/lint_readings.py [ID ...] [--summary]

Without IDs, every development. It lays the page out as a reader meets it (prose, the atoms shown,
the exercises with their explanations) and reports:

  far         a sentence sends the reader to a numbered or lettered item ("condition (ii)", "part 2",
              "Step 3") that stands more than 150 words back, or is not on the page
  look-back   a sentence sends the reader to a place ("the table at the start", "section 2", "above")
  self        the text speaks of the library, the development or its exercises, not of mathematics
  book        the text names a book, an author's chapter or a textbook
  repeated    a sentence of eight words or more stands on the page twice
  across      three or more numbered items run along one line instead of down the page
  guess       the reader is asked for a guess, and the page never comes back to it, or comes back only
              with "This was your guess", so that there is nothing to compare it with
  yes-no      Yes and No stand under a question that they do not answer ("Where is the mistake?")
  hint        a question to answer in writing has a hint (the owner wants none: docs/quality/questions.md)
  raw         a mark that the page does not understand (tools/form.py, which also stops a merge)
  alone       the reading links to no other reading, or no other reading links to it

A finding is a place to look at, not a verdict: some references are near enough to be harmless.
Exit code 0 always, unless a development cannot be read.
"""
import argparse
import re
import sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import form  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DEVS = ROOT / "library/developments"
FAR = 150  # words: about half a screen on a laptop, a screen on a phone

LABEL = r"\((?:[ivx]{1,4}|[a-h]|\d)\)|\d+"
POINT = re.compile(r"\b(conditions?|parts?|steps?|statements?|items?|cases?|rules?|claims?)\s+(" + LABEL + r")(?!\w)", re.I)
PLACE = re.compile(
    r"\b(?:sections?|checks?|exercises?)\s+\d+\b|\b(?:in|from) the (?:previous|last|next|first|opening) section\b"
    r"|\bat the (?:start|beginning|top) of (?:this|the) (?:development|page|lesson|reading)\b|\bthe (?:table|list|example|picture) (?:at the start|above|earlier)\b"
    r"|\b(?:as|we) (?:saw|have seen|noted|said) (?:above|earlier)\b|\bread \S+(?: \S+){0,3} again\b", re.I)
SELF = re.compile(r"\b(?:the|this) library(?:['’]s)?\b|\bArchē\b|\b(?:this|the next|the previous|another|an? later|an? earlier) (?:development|reading)\b|\b(?:the|this|next) checks?\b|\batoms?\b", re.I)
BOOK = re.compile(r"\btextbooks?\b|\bchapter \d+\b|\b(?:Roman|Aluffi|Rotman|Dummit|Lang|Isaacs|Hungerford|Herstein|Artin)(?:['’]s)? (?:book|text|chapter|theorem \d|exercise)\b", re.I)
MATHS = re.compile(r"\$\$[\s\S]+?\$\$|\$[^$]+\$")
GUESS = re.compile(r"^:::write guess\b", re.M)
RECALL = re.compile(r"^:::recall guess[ \t]*\n(.*?)^:::", re.M | re.S)
PAUSE = re.compile(r"^:::pause (?:yes|no)[ \t]*\n(.*?)^\+\+\+", re.M | re.S)
HINT = re.compile(r"^\+\+\+ (?:another )?hint\b", re.M)
OPEN = re.compile(r"\W*(?:(?:and|but|so|then|now),? +)?(?:which|what|where|how|why|who|whose|when)\b", re.I)
READ = re.compile(r"/read/(dev(?:\.[\w-]+)+)")
ATOMS = {p.stem: p for p in (ROOT / "library/atoms").glob("*/*.yaml")}


def body(atom):
    return yaml.safe_load(ATOMS[atom].read_text())["body"] if atom in ATOMS else ""


def pieces(dev):
    """(where, text) in reading order."""
    source = re.sub(r"\A---\n.*?\n---\n", "", (DEVS / f"{dev}.md").read_text(), flags=re.S)
    source = re.sub(r"^!\[[\w-]+\]\s*$", "", source, flags=re.M)
    prose = []
    n = 0
    for line in source.split("\n") + ["::end x"]:
        m = re.match(r"::(\w+)\s+(\S+)\s*$", line)
        if not m:
            if not line.startswith(":::"):
                prose.append(line)
            continue
        if "".join(prose).strip():
            yield "prose", "\n".join(prose)
        prose = []
        if m[1] in ("atom", "problem"):
            yield m[2], body(m[2])
        elif m[1] == "check":
            n += 1
            f = DEVS / dev / "checks" / f"{m[2]}.yaml"
            c = yaml.safe_load(f.read_text()) if f.exists() else {}
            yield f"exercise {n}", f"{c.get('question', '')}\n\n{c.get('explanation', '')}"


def sentences(text):
    held = []
    flat = MATHS.sub(lambda m: (held.append(m[0]), f"\x00{len(held) - 1}\x00")[1], re.sub(r"\[\[[^\]]*\]\]|(?<=\])\(/[^)]*\)", "LINK", text))
    back = lambda s: re.sub(r"\x00(\d+)\x00", lambda m: held[int(m[1])], s)
    for para in re.split(r"\n\s*\n|\n(?=[-(*])", flat):
        for s in re.split(r"(?<=[.?!:])\s+(?=[A-Z\x00*])", " ".join(para.split())):
            if s.strip():
                yield back(s.strip())


def guess(source):
    """What is wrong with the way a page comes back to the reader's guess, or None."""
    if not GUESS.search(source):
        return None
    back = RECALL.search(source)
    if not back:
        return "asked for, and never met again"
    text = MATHS.sub("M", back[1]).strip()
    if text.endswith(":") and not re.match(r"#|::|\Z", source[back.end():].lstrip()):
        return None  # What comes next is the comparison.
    # One sentence that only names the guess, with no question and nothing after it, answers nothing.
    if not text or re.match(r"This (?:was|is) ", text) and "?" not in text and not re.search(r"[.!:,] \S", text):
        return "shown again with nothing to compare it with"
    return None


def yes_no(source):
    """The questions with the buttons Yes and No that cannot be answered with yes or no."""
    found = []
    for m in PAUSE.finditer(source):
        parts = re.split(r"(?<=[.?!:])[\"”*_]*\s+", MATHS.sub("M", m[1]).strip())
        if all(OPEN.match(q) for q in parts if q.rstrip("*_\"”").endswith("?")):
            found.append(" ".join(m[1].split()))
    return found


def hints(source):
    """The lines on which a hint begins."""
    return [source.count("\n", 0, m.start()) + 1 for m in HINT.finditer(source)]


def links():
    """For each reading, the other readings that it links to."""
    return {p.stem: set(READ.findall(p.read_text())) - {p.stem} for p in DEVS.glob("dev.*.md")}


def lint(dev, joined):
    found = []
    source = (DEVS / f"{dev}.md").read_text()
    if wrong := guess(source):
        found.append(("guess", "the page", wrong, ""))
    for question in yes_no(source):
        found.append(("yes-no", "a pause", "not a question of yes or no", question[-170:]))
    for line in hints(source):
        found.append(("hint", f"line {line}", "questions have no hints", ""))
    for line, says in form.faults_of(DEVS / f"{dev}.md"):
        found.append(("raw", f"line {line}", "a mark that the page does not understand", says))
    if not joined[dev]:
        found.append(("alone", "the page", "links to no other reading", ""))
    if not any(dev in to for to in joined.values()):
        found.append(("alone", "the page", "no other reading links to it", ""))
    words = 0
    defined = {}  # label -> word count where it last stood as a label
    said = {}
    for where, text in pieces(dev):
        # Labels are those that begin an item, wherever the item is.
        here = {}
        for m in re.finditer(r"(?:^|[\s;:.])[*_]*(?:Step |Part )?(\((?:[ivx]{1,4}|[a-h]|\d)\)|\d+(?=\.))[*_]*[. ]", MATHS.sub(lambda m: "x" * len(m[0]), text), re.M):
            here.setdefault(m[1].strip("()"), words + len(text[: m.start()].split()))
        at = 0
        for s in sentences(text):
            at = text.find(s[:25], at) if s[:25] in text[at:] else at
            now = words + len(text[:at].split())
            plain = MATHS.sub("M", s)
            for m in POINT.finditer(plain):
                label = m[2].strip("()")
                stood = here.get(label, defined.get(label))
                if stood is None:
                    found.append(("far", where, f"{m[0]}: not on this page before", s))
                elif now - stood > FAR:
                    found.append(("far", where, f"{m[0]}: {now - stood} words back", s))
            for kind, rule in (("look-back", PLACE), ("self", SELF), ("book", BOOK)):
                if m := rule.search(plain):
                    found.append((kind, where, m[0], s))
            if len(re.findall(r"\((?:[ivx]{1,4}|[a-h]|\d)\)", plain)) >= 3 and not re.match(r"\((?:i|a|1)\)[^()]*$", plain):
                found.append(("across", where, "items along a line", s))
            key = re.sub(r"\W+", " ", s).lower().strip()
            if len(key.split()) >= 8:
                if key in said:
                    found.append(("repeated", where, f"also in {said[key]}", s))
                said.setdefault(key, where)
        defined.update(here)
        words += len(text.split())
    return words, found


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--summary", action="store_true", help="one row for each development")
    a = ap.parse_args()
    ids = a.ids or sorted(p.stem for p in DEVS.glob("dev.*.md"))
    kinds = ["far", "look-back", "self", "book", "repeated", "across", "guess", "yes-no", "raw", "alone"]
    if a.summary:
        print("  ".join(f"{k:>9}" for k in ["words", *kinds]))
    total = dict.fromkeys(kinds, 0)
    joined = links()
    for dev in ids:
        if not (DEVS / f"{dev}.md").exists():
            sys.exit(f"{dev}: no such development")
        words, found = lint(dev, joined)
        count = {k: sum(f[0] == k for f in found) for k in kinds}
        for k in kinds:
            total[k] += count[k]
        if a.summary:
            print("  ".join(f"{v:>9}" for v in [words, *count.values()]), "", dev)
            continue
        print(f"\n{dev}: {words} words, {len(found)} places to look at")
        for kind, where, what, s in found:
            print(f"  {kind:9} {where}: {what}" + (f"\n            {s[:170]}" if s else ""))
    if a.summary:
        print("  ".join(f"{v:>9}" for v in ["", *total.values()]), "  all")


if __name__ == "__main__":
    main()
