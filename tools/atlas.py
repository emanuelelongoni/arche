#!/usr/bin/env python3
"""Join the proposals for the fields of mathematics into one atlas.

    python3 tools/atlas.py            # report: inquiries, bridges, what does not resolve
    python3 tools/atlas.py --write    # also renew the generated part of the atlas

Reads docs/proposals/mathematics/*.md. An inquiry is a list item that asks a question and carries a
mark (**Exists**, **Enough**, **Some**, **Nothing**). A bridge is a row of a table under "Bridges".
A bridge is resolved when "Inquiry here" is an inquiry of its own field, and joined when "What is
there" is one of the other field. Exit code 1 if a row has an unknown field or kind, or an
"Inquiry here" that is not an inquiry.
"""
import collections
import difflib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent / "docs/proposals/mathematics"
ATLAS = HERE / "README.md"
FIELDS = ["group-theory", "ring-theory", "linear-algebra", "fields-and-galois", "other-algebra", "category-theory",
          "logic-and-set-theory", "topology", "geometry", "analysis", "number-theory", "combinatorics", "probability",
          "dynamics", "computation", "physics"]
KINDS = ["uses", "is a case of", "same proof", "same theorem", "dual", "dictionary"]
SECTIONS = {"number theory": "number-theory", "combinatorics": "combinatorics", "probability": "probability",
            "dynamics": "dynamics", "computation": "computation", "mathematical physics": "physics", "physics": "physics"}
START, END = "<!-- made by tools/atlas.py -->", "<!-- end -->"
plain = lambda s: re.sub(r"[\s`*]+", " ", re.sub(r"\([^()]*\)", "", s)).strip(" ?.").lower()


def pieces():
    """(field, text) for each proposal; other-fields.md holds one field in each section."""
    for f in sorted(HERE.glob("*.md")):
        if f == ATLAS:
            continue
        if f.stem in FIELDS:
            yield f.stem, f.read_text()
        else:
            for part in re.split(r"^## ", f.read_text(), flags=re.M)[1:]:
                head = part.split("\n", 1)[0].lower()
                field = next((v for k, v in SECTIONS.items() if k in head), None)
                if field:
                    yield field, part


def main():
    inquiries, bridges, faults = collections.defaultdict(dict), [], []
    texts = list(pieces())
    for field, text in texts:
        for q, mark in re.findall(r"^\s*(?:-|\d+\.)\s+(.+?\?)[^\n]*?\*\*(Exists|Enough|Some|Nothing)\b", text, re.M):
            inquiries[field][plain(q)] = (re.sub(r"\*\*", "", q).strip(), mark)

    def find(q, field):
        """The inquiry of that name, or the only one that begins with it."""
        q = plain(q)
        if q in inquiries[field]:
            return q
        longer = [k for k in inquiries[field] if k.startswith(q)]
        return longer[0] if len(longer) == 1 else None

    near = lambda q, field: (difflib.get_close_matches(plain(q), inquiries[field], 1, 0.6) or [None])[0]
    for field, text in texts:
        for row in re.findall(r"^\|(.+)\|\s*$", text, re.M):
            c = [x.strip() for x in re.split(r"(?<!\\)\|", row)]
            if len(c) != 5 or c[0] == "Inquiry here" or set(c[0]) <= {"-", ":"}:
                continue
            here, there, what, kind, carrier = c[0], c[1].strip("`"), c[2], c[3].strip("`"), c[4]
            if there not in FIELDS or kind not in KINDS:
                faults.append(f"{field}: unknown field or kind: {there} / {kind}")
                continue
            start = find(here, field)
            if not start:
                faults.append(f"{field}: not an inquiry here: {here}   near: {near(here, field)}")
            joined = find(what, there)
            bridges.append((field, start or plain(here), there, what, kind, carrier, joined))
    seen, both = set(), []
    for b in bridges:  # a bridge written down on both sides is one bridge
        ends = frozenset([(b[0], b[1]), (b[2], b[6] or b[3])])
        if ends not in seen:
            seen.add(ends)
            both.append(b)
    bridges = both
    total = sum(map(len, inquiries.values()))
    print(f"{total} inquiries in {sum(map(bool, inquiries.values()))} fields; {len(bridges)} bridges, {sum(bool(b[6]) for b in bridges)} of them joined at both ends")
    for b in bridges:
        if not b[6]:
            print(f"  open end: {b[0]} -> {b[2]}: {b[3]}   near: {near(b[3], b[2])}")
    degree = collections.Counter()
    ends = collections.defaultdict(set)
    for f, here, t, what, kind, _, joined in bridges:
        a = (f, here)
        degree[a] += 1
        ends[a].add(t)
        if joined:
            degree[(t, joined)] += 1
            ends[(t, joined)].add(f)
    knots = [k for k in sorted(degree, key=lambda k: (-len(ends[k]), -degree[k], k)) if k[1] in inquiries[k[0]]]
    marks = {f: collections.Counter(m for _, m in inquiries[f].values()) for f in FIELDS}
    pair = collections.Counter(tuple(sorted((b[0], b[2]))) for b in bridges)
    out = ["**The fields.**", "", "| Field | Inquiries | Exists | Enough | Some | Nothing | Bridges | Strongest neighbours |", "|---|---:|---:|---:|---:|---:|---:|---|"]
    for f in FIELDS:
        if not inquiries[f]:
            continue
        by = collections.Counter({(a if b == f else b): n for (a, b), n in pair.items() if f in (a, b) and a != b})
        best = ", ".join(f"{g.replace('-', ' ')} ({n})" for g, n in by.most_common(3))
        m = marks[f]
        out.append(f"| {f.replace('-', ' ')} | {len(inquiries[f])} | {m['Exists']} | {m['Enough']} | {m['Some']} | {m['Nothing']} | {sum(by.values())} | {best} |")
    out += ["", "**The knots.** The inquiries from which bridges lead into the most other fields.", "", "| Inquiry | Field | Mark | Leads into |", "|---|---|---|---|"]
    for k in knots[:20]:
        q, mark = inquiries[k[0]][k[1]]
        out.append(f"| {q} | {k[0].replace('-', ' ')} | {mark} | {', '.join(sorted(x.replace('-', ' ') for x in ends[k]))} |")
    kinds = collections.Counter(b[4] for b in bridges)
    out += ["", "**The kinds of bridge.** " + ", ".join(f"{k}: {kinds[k]}" for k in KINDS) + "."]
    for x in faults:
        print("  FAULT", x)
    if "--write" in sys.argv:
        s = ATLAS.read_text()
        a, b = s.index(START) + len(START), s.index(END)
        ATLAS.write_text(s[:a] + "\n\n" + "\n".join(out) + "\n\n" + s[b:])
    else:
        print("\n".join(out))
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
