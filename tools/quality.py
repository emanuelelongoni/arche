#!/usr/bin/env python3
"""Keep the record of how each text was written, lifted, sparked and checked.

    python3 tools/quality.py                          check the checklist and all records
    python3 tools/quality.py status [<id or prefix> …] what each text has, and what comes next
    python3 tools/quality.py files <id>               the files of a text, and the mark of their state
    python3 tools/quality.py note <id> <pass> --by "Opus 5.6" --says "…"
                                                      enter a pass: draft, lift, spark, compare, check or audit.
                                                      A check adds --stands yes|again: is this the page to give, or does it need
                                                      another round? A comparison adds --won new|old|tie --sure 84
    python3 tools/quality.py questions <id>           the exercises and problems of a text without their answers, to solve first
    python3 tools/quality.py place <id>               where a reading stands on the paths of its readers: what all of them have
                                                      read before, what comes next to it, and what later readings take from it
    python3 tools/quality.py learned <id> worked|failed|nothing --about <item, brief or new> --seen-by writer|reader|owner
                                    --by "Opus 5.6" --says "…"
                                                      note what other texts can learn from this one
    python3 tools/quality.py lessons [<branch> …]     the notes on which nobody has decided yet, here and on branches
    python3 tools/quality.py decide <id>#<number> … --became "…"
                                                      say what a note became in the checklist, or why nothing

An audit brings its verdicts in a file: --verdicts audit.yaml, in the form of docs/quality/briefs/audit.md.
docs/quality/README.md explains it all. The record says what was done, and not that the text is good.
"""
import argparse
import datetime
import hashlib
import pathlib
import re
import subprocess
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
PASSES = ("draft", "lift", "spark", "compare", "check", "audit")
KINDS = ("worked", "failed", "nothing")
SEEN_BY = ("writer", "reader", "owner")
STANDS = ("yes", "again")
VERDICTS = ("meets", "slip", "short", "none")
LIVE = re.compile(r"^:{2,3}live\s+([a-z0-9-]+/[a-z0-9-]+)", re.M)


def read(path):
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def checklist(root=ROOT):
    return read(root / "docs/quality/checklist.yaml")


def files(text, root=ROOT):
    """What a reader meets in a reading, and the claims behind it."""
    source = root / f"library/developments/{text}.md"
    if not source.exists():
        raise SystemExit(f"{text}: there is no reading of this name")
    found = [source, root / f"library/drills/{text}.yaml"]
    found += sorted(p for p in (root / f"library/developments/{text}").rglob("*") if p.is_file())
    found += [root / f"web/components/study/hands/{name}.tsx"
              for name in sorted(set(LIVE.findall(source.read_text(encoding="utf-8"))))]
    return [p for p in found if p.exists()]


def missing_notes(text, root=ROOT):
    """Marks of margin notes whose note is gone. Inside a fold nobody sees them: the page then prints "Missing note"."""
    source = files(text, root)[0].read_text(encoding="utf-8")
    return sorted(set(re.findall(r"\[\^([^\]\s]+)\](?!:)", source)) - set(re.findall(r"^\[\^([^\]\s]+)\]:", source, re.M)))


def questions(text, root=ROOT):
    """The questions to answer in writing and the problems, without hints and answers, so that one can solve them first."""
    source, found = files(text, root)[0].read_text(encoding="utf-8"), []
    for m in re.finditer(r"^:::write \S+ \w+[ \t]*\|?[ \t]*(.*)\n([\s\S]*?)^(?:\+\+\+|:::)|^::problem (\S+)", source, re.M):
        if m[3]:
            atom = next((root / "library/atoms").glob(f"*/{m[3]}.yaml"), None)
            found.append(f"## {m[3]}\n{read(atom)['body'].strip() if atom else 'this problem does not exist'}")
        else:
            found.append(f"## {m[1]}\n{m[2].strip()}")
    return found


def plan(root=ROOT):
    """The designed readings: {inquiry/reading: reading}, each with the question of its inquiry and its place there."""
    found = {}
    for path in sorted((root / "docs/proposals/levels/designs").glob("*.yaml")):
        design = read(path)
        row = [f"{path.stem}/{r['id']}" for r in design["readings"]]
        for n, r in enumerate(design["readings"]):
            found[row[n]] = r | {"asks": design["question"], "row": row, "at": n}
    return found


def place(text, root=ROOT):
    """What a writer may count on, and what others count on. Many paths cross a reading, and only its needs lie on all of them."""
    readings = plan(root)
    here = next((k for k, r in readings.items() if r.get("exists") == text), None)
    if not here:
        return [f"{text}: no design has this reading, so its place is not known"]
    me = readings[here]

    def needs(key, seen):
        for other in readings.get(key, {}).get("needs") or {}:
            if other not in seen:
                seen.add(other)
                needs(other, seen)
        return seen

    def name(key):
        r = readings.get(key)
        return f"{r['question']} ({r.get('exists') or f'{key}, not written'})" if r else f"{key} (not designed)"

    direct, later = me.get("needs") or {}, {k: r["needs"][here] for k, r in readings.items() if here in (r.get("needs") or {})}
    older = sorted(needs(here, set()) - set(direct))
    row = me["row"]
    beside = [f"{word}: {name(row[n])}" for word, n in (("before", me["at"] - 1), ("after", me["at"] + 1)) if 0 <= n < len(row) and row[n] not in {*direct, *older}]
    listed = lambda lines: [f"- {line}" for line in lines] or ["- nothing"]
    return ["## The inquiry", f"{me['asks']} This is reading {me['at'] + 1} of {len(row)}, role: {me.get('role', 'not said')}.",
            "## Every reader has read or knows, and the text uses", *listed(f"{name(k)}: {why}" for k, why in direct.items()),
            "## Every reader has read or knows before that", *listed(map(name, older)),
            "## Beside it in the inquiry, but not on every path", *listed(beside),
            "## Later readings take from it", *listed(f"{name(k)}: {why}" for k, why in later.items())]


def without_certificates(x):
    if isinstance(x, dict):
        return {k: without_certificates(v) for k, v in x.items() if k != "lean"}
    return [without_certificates(v) for v in x] if isinstance(x, list) else x


def state(text, root=ROOT):
    """A short mark of what a reader sees. A new certificate or a line of the front matter does not change it."""
    mark = hashlib.sha256()
    for path in files(text, root):
        if path.name == "mathematics.yaml" or path.suffix == ".html":
            continue
        content = path.read_text(encoding="utf-8", errors="replace")
        if path.suffix == ".md":
            content = re.sub(r"\A---\n.*?\n---\n", "", content, flags=re.S)
        elif path.suffix == ".yaml":
            content = repr(without_certificates(yaml.safe_load(content)))
        mark.update(f"{path.name}\0{content}\0".encode())
    return mark.hexdigest()[:12]


def newer(version, items):
    return [i["id"] for i in items["floor"] if i["since"] > version]


def ready_for_astra(text, root=ROOT):
    """Astra reads a text only after all three passes of Opus (the owner, 1 January 2027).

    True if a lift and after it a spark are on record. A spark that changed nothing is entered too. The draft need
    not be on record, since the readings from before that day have none, and there is no lift without a text.
    """
    path = root / f"library/quality/{text}.yaml"
    last = {p["pass"]: n for n, p in enumerate(read(path)["passes"])} if path.exists() else {}
    return "lift" in last and last["lift"] < last.get("spark", -1)


def preferred(entry):
    """Was the new version clearly preferred? Below 75 per cent a reader cannot tell two texts apart (loops.md)."""
    return entry["won"] == "new" and entry["sure"] >= 75


def situation(record, now, items):
    """(what was done, what comes next)"""
    passes = record["passes"] if record else []
    last = {p["pass"]: n for n, p in enumerate(passes)}
    done = " ".join(p for p in PASSES if p in last) or "-"
    short = slips = []
    if "audit" in last:
        verdicts = passes[last["audit"]]["verdicts"]
        short, slips = ([k for k, v in verdicts.items() if v["is"] == kind] for kind in ("short", "slip"))
    if "lift" not in last:
        if "audit" in last and not short and passes[last["audit"]]["state"] == now:
            return done, f"mend the slips: {', '.join(slips)}" if slips else "nothing: an audit found no gap"
        return done, "lift" + (f" ({', '.join(short)})" if short else "")
    if last.get("spark", -1) < last["lift"]:
        return done, "spark"
    if last.get("compare", -1) > last["spark"] and not preferred(passes[last["compare"]]):
        return done, "another round, since this version was not clearly preferred"
    if last.get("check", -1) < last["spark"]:
        return done, "check"
    check = passes[last["check"]]
    if check.get("stands") == "again":
        rounds = sum(p.get("stands") == "again" for p in passes)
        return done, "set it aside: the old version stays" if rounds > 1 else "a second round, since it does not stand yet"
    if check["state"] != now:
        return done, "check (the text has changed since)"
    if late := newer(check["checklist"], items):
        return done, f"look at the new items: {', '.join(late)}"
    if not any(note["after"] > last["check"] for note in record.get("learned", [])):
        return done, "note what other texts can learn from it (learned)"
    return done, "nothing"


def subjects(items, root=ROOT):
    """What a note can be about."""
    return {i["id"] for part in ("floor", "trial", "palette") for i in items.get(part, [])} | {
        p.stem for p in (root / "docs/quality/briefs").glob("*.md")} | {"new"}


def wrong_note(entry, about):
    bad = [f"`{k}` is missing" for k in ("kind", "by", "date", "checklist", "after", "says") if not entry.get(k)]
    if entry.get("kind") not in KINDS:
        bad.append("the kind is worked, failed or nothing")
    elif entry["kind"] != "nothing":
        if entry.get("about") not in about:
            bad.append(f"{entry.get('about')} is no item of the checklist, no brief and not `new`")
        if entry.get("seen_by") not in SEEN_BY:
            bad.append("seen by whom: writer, reader or owner")
    return bad


def decisions(root=ROOT):
    path = root / "docs/quality/decisions.yaml"
    return (read(path) or {}) if path.exists() else {}


def records_on(branch, root=ROOT):
    """The records on another branch, which a lane has pushed and nobody has merged yet."""
    git = lambda *a: subprocess.run(["git", *a], cwd=root, capture_output=True, text=True, check=True).stdout
    names = git("ls-tree", "--name-only", branch, "library/quality/").split()
    return {pathlib.Path(n).stem: yaml.safe_load(git("show", f"{branch}:{n}")) for n in names if n.endswith(".yaml")}


def undecided(records, decided):
    """{what it is about: [(mark of the note, note)]}. Each note has the mark <id of the text>#<number>."""
    found = {}
    for text, record in sorted(records.items()):
        for n, entry in enumerate(record.get("learned", []), 1):
            if entry["kind"] != "nothing" and f"{text}#{n}" not in decided:
                found.setdefault(entry["about"], []).append((f"{text}#{n}", entry))
    return found


def problems(root=ROOT):
    bad, items = [], checklist(root)
    ids = [i["id"] for part in ("floor", "trial", "palette") for i in items.get(part, [])]
    bad += [f"checklist: {i} stands twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for part, keys in (("floor", ("asks", "see", "seen")), ("trial", ("asks", "see", "seen")), ("palette", ("idea", "seen"))):
        for item in items.get(part, []):
            bad += [f"checklist: {item['id']} has no `{k}`" for k in (*keys, "since") if not item.get(k)]
            if item.get("since", 0) > items["version"]:
                bad.append(f"checklist: {item['id']} is newer than the checklist")
            bad += [f"checklist: {item['id']} names {name}, which does not exist"
                    for name in re.findall(r"dev\.[a-z0-9.-]*[a-z0-9]", str(item.get("seen")))
                    if not (root / f"library/developments/{name}.md").exists()]
    floor = {i["id"]: i for i in items["floor"]}
    for path in sorted((root / "library/quality").glob("*.yaml")):
        name, record = path.stem, read(path)
        if record.get("text") != name or not (root / f"library/developments/{name}.md").exists():
            bad.append(f"{path.name}: `text` must be the name of the file and of a reading")
        for n, entry in enumerate(record.get("passes") or [], 1):
            where = f"{path.name}, entry {n}"
            bad += [f"{where}: `{k}` is missing" for k in ("pass", "by", "date", "checklist", "state", "says")
                    if not entry.get(k)]
            if entry.get("pass") not in PASSES:
                bad.append(f"{where}: {entry.get('pass')} is no pass")
            if not 1 <= entry.get("checklist", 0) <= items["version"]:
                bad.append(f"{where}: there is no version {entry.get('checklist')} of the checklist")
            if entry.get("pass") == "compare" and not fair(entry):
                bad.append(f"{where}: a comparison says `won` (new, old or tie) and `sure` (50 to 100)")
            if entry.get("pass") == "check" and entry.get("checklist", 0) >= 5 and entry.get("stands") not in STANDS:
                bad.append(f"{where}: a check says whether the page `stands`: yes or again")
            if entry.get("pass") == "audit":
                bad += [f"{where}: {b}" for b in wrong_verdicts(entry, floor)]
        for n, entry in enumerate(record.get("learned") or [], 1):
            bad += [f"{path.name}, note {n}: {b}" for b in wrong_note(entry, subjects(items, root))]
    bad += [f"decisions.yaml: {mark} says nothing" for mark, became in decisions(root).items() if not became]
    return bad


def fair(entry):
    return entry.get("won") in ("new", "old", "tie") and 50 <= (entry.get("sure") or 0) <= 100


def wrong_verdicts(entry, floor):
    given, bad = entry.get("verdicts") or {}, []
    bad += [f"no verdict on {i}" for i, item in floor.items()
            if i not in given and item["since"] <= entry.get("checklist", 0)]
    for i, v in given.items():
        if v.get("is") not in VERDICTS:
            bad.append(f"{i}: the verdict is meets, slip, short or none")
        elif v["is"] == "none" and "where" not in floor.get(i, {"where": ""}):
            bad.append(f"{i} holds for every text, so `none` is no verdict on it")
        elif v["is"] != "none" and not v.get("at"):
            bad.append(f"{i}: a verdict needs a quotation or a place")
        elif v["is"] in ("slip", "short") and not v.get("mend"):
            bad.append(f"{i}: say what would mend it")
    return bad


def note(args, root=ROOT):
    items, path = checklist(root), root / f"library/quality/{args.text}.yaml"
    entry = {"pass": args.kind, "by": args.by, "date": datetime.date.today(), "checklist": items["version"],
             "state": state(args.text, root), "says": args.says}
    if gone := missing_notes(args.text, root):
        raise SystemExit(f"these margin notes are gone, and their marks are still in the text: {', '.join(gone)}")
    if args.kind == "compare":
        entry |= {"won": args.won, "sure": args.sure}
        if not fair(entry):
            raise SystemExit("a comparison needs --won new|old|tie and --sure from 50 to 100")
    if args.kind == "check":
        entry["stands"] = args.stands
        if args.stands not in STANDS:
            raise SystemExit("a check needs --stands yes, or --stands again if the page needs another round")
    if args.kind == "audit":
        if not args.verdicts:
            raise SystemExit("an audit needs --verdicts")
        entry["verdicts"] = read(pathlib.Path(args.verdicts))["verdicts"]
        if bad := wrong_verdicts(entry, {i["id"]: i for i in items["floor"]}):
            raise SystemExit("\n".join(bad))
    record = read(path) if path.exists() else {"text": args.text, "passes": []}
    record["passes"].append(entry)
    write(path, record)
    print(f"{args.text}: {args.kind} entered. Next: {situation(record, entry['state'], items)[1]}")


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(yaml.safe_dump(content, sort_keys=False, allow_unicode=True, width=110), encoding="utf-8")


def learned(args, root=ROOT):
    items, path = checklist(root), root / f"library/quality/{args.text}.yaml"
    if not path.exists():
        raise SystemExit(f"{args.text} has no record yet: enter the pass first")
    record = read(path)
    entry = {"kind": args.kind, "about": args.about, "seen_by": args.seen_by, "by": args.by,
             "date": datetime.date.today(), "checklist": items["version"], "after": len(record["passes"]),
             "says": args.says}
    entry = {k: v for k, v in entry.items() if v is not None}
    if bad := wrong_note(entry, subjects(items, root)):
        raise SystemExit("\n".join(bad))
    record.setdefault("learned", []).append(entry)
    write(path, record)
    print(f"{args.text}#{len(record['learned'])} noted")


def lessons(branches, root=ROOT):
    records = {p.stem: read(p) for p in (root / "library/quality").glob("*.yaml")}
    for branch in branches:
        for text, record in records_on(branch, root).items():
            if len(record.get("learned", [])) >= len(records.get(text, {}).get("learned", [])):
                records[text] = record
    found = undecided(records, decisions(root))
    for about, notes in sorted(found.items(), key=lambda x: -len(x[1])):
        print(f"{about}: {len({mark.split('#')[0] for mark, _ in notes})} texts")
        for mark, entry in notes:
            print(f"    {mark} {entry['kind']}, seen by the {entry['seen_by']}: {entry['says']}")
    if not found:
        print("no note waits for a decision")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command")
    sub.add_parser("status").add_argument("names", nargs="*")
    sub.add_parser("files").add_argument("text")
    sub.add_parser("questions").add_argument("text")
    sub.add_parser("place").add_argument("text")
    n = sub.add_parser("note")
    n.add_argument("text")
    n.add_argument("kind", choices=PASSES)
    n.add_argument("--by", required=True)
    n.add_argument("--says", required=True)
    n.add_argument("--verdicts")
    n.add_argument("--stands", choices=STANDS)
    n.add_argument("--won", choices=("new", "old", "tie"))
    n.add_argument("--sure", type=int)
    w = sub.add_parser("learned")
    w.add_argument("text")
    w.add_argument("kind", choices=KINDS)
    w.add_argument("--about")
    w.add_argument("--seen-by", choices=SEEN_BY)
    w.add_argument("--by", required=True)
    w.add_argument("--says", required=True)
    sub.add_parser("lessons").add_argument("branches", nargs="*")
    d = sub.add_parser("decide")
    d.add_argument("marks", nargs="+")
    d.add_argument("--became", required=True)
    args = ap.parse_args()
    if args.command == "files":
        print(*(p.relative_to(ROOT) for p in files(args.text)), sep="\n")
        print("state", state(args.text))
    elif args.command == "questions":
        print(*questions(args.text), sep="\n\n")
    elif args.command == "place":
        print(*place(args.text), sep="\n")
    elif args.command == "note":
        note(args)
    elif args.command == "learned":
        learned(args)
    elif args.command == "lessons":
        lessons(args.branches)
    elif args.command == "decide":
        if odd := [m for m in args.marks if not re.fullmatch(r"dev\.[a-z0-9.-]+#[1-9][0-9]*", m)]:
            raise SystemExit(f"a note is named <id of the text>#<number>: {', '.join(odd)}")
        write(ROOT / "docs/quality/decisions.yaml", decisions() | {m: args.became for m in args.marks})
    elif args.command == "status":
        items = checklist()
        records = {p.stem: read(p) for p in (ROOT / "library/quality").glob("*.yaml")}
        texts = sorted(p.stem for p in (ROOT / "library/developments").glob("dev.*.md")
                       if (any(p.stem.startswith(n) for n in args.names) if args.names else p.stem in records))
        for text in texts:
            done, after = situation(records.get(text), state(text), items)
            print(f"{text}\n    done: {done}\n    next: {after}")
        if not texts:
            print("no text with a record" if not args.names else "no reading of this name")
    else:
        bad = problems()
        print("\n".join(bad) or f"checklist {checklist()['version']} and the records are in order")
        return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
