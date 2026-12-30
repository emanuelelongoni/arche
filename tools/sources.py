#!/usr/bin/env python3
"""Check the records of the sources behind the readings that rest on texts and not only on proofs.

    python3 tools/sources.py                  # every reading that has a sources.yaml
    python3 tools/sources.py --copies DIR     # also look for each quotation in the saved copy DIR/<copy>
    python3 tools/sources.py --brief ID       # the passages of one reading as a second reader gets them

docs/proposals/philosophy/README.md says what the records are for and explains the fields. Reported are: a record
without one of its fields; an address on the page that no record has; a quotation on the page that stands in no
record; a passage that the page does not use; a passage that no second reader has compared with its source.
Exit code 1 if there is a fault. That a quotation is in a record does not show that it is understood rightly:
this is what the second reader is for.
"""
import argparse
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
DEVS = ROOT / "library/developments"
ACCESS = {"direct": "Read", "through": "Read through", "abstract": "Abstract only"}
STANCES = {"asserts", "reports", "rejects", "asks", "measures"}
LONG = 6  # a quotation of so many words has to be in a record, or among the examples


def plain(text):
    """The words alone, so that line breaks, italics, dashes and the kind of quotation marks do not matter."""
    text = re.sub(r"(?<=[^\W\d_])-\s+(?=[^\W\d_])", "", re.sub(r"[*_]", "", text))  # a word that was cut at the end of a line
    return " ".join(re.findall(r"\w+", text.casefold()))


def quotations(page):
    """What stands between quotation marks on the page, except what the page marks as shorter than LONG words."""
    text = re.sub(r"\A---\n.*?\n---\n", "", page, flags=re.S)
    text = re.sub(r"^>[ ]?", "", text, flags=re.M).replace("“", '"').replace("”", '"')
    for block in re.split(r"\n\s*\n", text):
        parts = block.split('"')
        yield from (q for q in parts[1::2] if len(plain(q).split()) >= LONG)


def pieces(quotation):
    """A quotation may leave something out with three dots, and then each piece has to be there."""
    return [p for p in map(plain, re.split(r"…|\.\.\.", quotation)) if p]


def holds(text, quotation):
    return all(p in text for p in pieces(quotation))


def check(page, record, copies=None):
    faults, works, held = [], record.get("works") or [], []
    links = set(re.findall(r"\]\((https?://[^)\s]+)\)", page))
    for w in works:
        me = w.get("id", "?")
        faults += [f"{me}: no {k}" for k in ("id", "work", "url", "access", "opened", "rights", "passages") if not w.get(k)]
        if w.get("access") not in ACCESS:
            faults.append(f"{me}: access is one of {', '.join(ACCESS)}")
        links = {u for u in links if not u.startswith(w.get("url") or "\n")}
        copy = plain((copies / w["copy"]).read_text(encoding="utf-8", errors="ignore")) if copies and w.get("copy") else None
        for n, p in enumerate(w.get("passages") or [], 1):
            where = f"{me}, passage {n}"
            faults += [f"{where}: no {k}" for k in ("place", "quote", "says", "stance", "used") if not p.get(k)]
            if p.get("stance") not in STANCES:
                faults.append(f"{where}: stance is one of {', '.join(sorted(STANCES))}")
            if plain(p.get("used", "")) not in plain(page):
                faults.append(f"{where}: the page does not have the words under used: {p.get('used', '')[:60]}")
            if not (p.get("second_reader") or {}).get("verdict"):
                faults.append(f"{where}: no second reader")
            if copy is not None and not holds(copy, p.get("found_as") or p.get("quote", "")):  # found_as: a scan misread
                faults.append(f"{where}: not in the saved copy: {p.get('quote', '')[:60]}")
            held += [plain(p.get(k, "")) for k in ("quote", "translation")]
    faults += [f"an address without a record: {u}" for u in sorted(links)]
    held += [plain(e) for e in record.get("examples") or []]
    faults += [f"a quotation without a record: {q[:80]}" for q in quotations(page) if not any(holds(h, q) for h in held)]
    return faults


def brief(record):
    """Source and sentence without our paraphrase, which the second reader must not see."""
    for w in record["works"]:
        print(f"\n## {w['work']}\ncopy: {w.get('copy', '-')}; address: {w['url']}; how we know it: {ACCESS[w['access']]}")
        for n, p in enumerate(w["passages"], 1):
            print(f"\n{w['id']} {n}, {p['place']}\n  quotation: {p['quote']}")
            if p.get("translation"):
                print(f"  our translation: {p['translation']}")
            print(f"  the page says: {p['used']}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--copies", type=Path)
    ap.add_argument("--brief", metavar="ID")
    args = ap.parse_args()
    if args.brief:
        return brief(yaml.safe_load((DEVS / args.brief / "sources.yaml").read_text(encoding="utf-8")))
    faults = works = passages = 0
    files = sorted(DEVS.glob("*/sources.yaml"))
    for f in files:
        record = yaml.safe_load(f.read_text(encoding="utf-8"))
        page = (DEVS / f"{f.parent.name}.md").read_text(encoding="utf-8")
        for fault in check(page, record, args.copies):
            print(f"{f.parent.name}: {fault}")
            faults += 1
        works += len(record["works"])
        passages += sum(len(w.get("passages") or []) for w in record["works"])
    print(f"{len(files)} readings with sources, {works} works, {passages} passages, {faults} faults")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
