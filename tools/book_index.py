"""Follow a book through the atoms that carry its mathematics, and back.

  python3 tools/book_index.py --check       validate every chapter and the generated pages
  python3 tools/book_index.py --write       regenerate the readable pages
  python3 tools/book_index.py --summary     totals as JSON, each with what it is out of
  python3 tools/book_index.py --gaps        every unit that is partial, missing or faulty in print
"""
import argparse
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"
KINDS = {"result": "t", "example": "e", "exercise": "x", "definition": "n", "argument": "n"}
NAMES = {"t": "Result", "e": "Example", "x": "Exercise"}
STATUS = {"exact": "Exact", "stronger": "From a stronger result", "partial": "Partial", "missing": "**Missing**"}
TASKS = {"order-lines": "order the lines", "fill-step": "fill the step", "true-false": "true or false",
         "find-flaw": "find the flaw", "example-hunt": "find an example"}


def unique(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError(f"duplicate key in {[k for k, _ in items]}")
    return result


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def atoms(library):
    """The few fields the pages show, read as text: parsing 20,000 YAML files takes minutes."""
    found, proofs = {}, defaultdict(list)
    # Older Lean files name their atom in a comment above the declaration.
    evidence = library / "evidence/lean-declarations.json"
    noted = {key for row in (load(evidence) if evidence.exists() else [])
             for key in (row.get("preceding_source_annotation") or {}).get("ids", [])}
    for path in (library / "atoms").glob("*/*.yaml"):
        text = path.read_text(encoding="utf-8")
        top = dict(re.findall(r"^(kind|proves|solves|refutes):[ ]+(\S+)[ ]*$", text, re.M))
        form = re.search(r"^  form: (\S+)", text, re.M) if top.get("kind") == "problem" else None
        found[path.stem] = dict(kind=top.get("kind"), path=path, form=form and form[1],
                                target=top.get("proves") or top.get("solves") or top.get("refutes"),
                                lean="certificate" if re.search(r"^lean:", text, re.M)
                                else "comment" if path.stem in noted else None)
        if found[path.stem]["target"]:
            proofs[found[path.stem]["target"]].append(path.stem)
    return found, proofs


def order(key):
    return int(key) if key.isdigit() else 1000 + ord(key)


def chapters(book):
    """Every chapter record of one book, in the order of the book."""
    paths = [p for p in book.glob("chapter-*.json")]
    return [(p, load(p)) for p in sorted(paths, key=lambda p: order(p.stem[8:]))]


def entry_atoms(entry):
    """Every atom an entry links, with the reason for the link."""
    for key in entry["atoms"]:
        yield key, "match"
    for field in ("proof", "answer"):
        for key in entry.get(field, {}).get("atoms", []):
            yield key, field
    for key in entry.get("print", {}).get("corrected", []):
        yield key, "correction"


def expected_units(code, record):
    """The printed labels that must have an entry."""
    expected = record["expected"]
    for field, letter in (("results", "t"), ("examples", "e")):
        for label in expected[field]:
            yield f"{code}.{letter}{label}"
    for number, parts in expected["exercises"].items():
        base = f"{code}.x{record['chapter']}.{number}"
        yield from [f"{base}.{p}" for p in parts] or [base]


def errors(book, known, maps):
    """Plain sentences, one for each fault in one book's index."""
    schema = Draft202012Validator(load(ROOT / "schema/book-index.schema.json"))
    edition = load(book / "edition.json")
    code = edition["code"]
    seen, recorded = set(), set()
    covered_maps, open_units = set(), []
    for path, record in chapters(book):
        name = path.stem
        shape = list(schema.iter_errors(record))
        if shape:
            yield from (f"{name}: {fault.json_path}: {fault.message[:200]}" for fault in shape)
            continue
        key = record["chapter"]
        if path.stem != f"chapter-{key}" or record["edition"] != code or key not in edition["chapters"]:
            yield f"{name}: file name, edition and chapter disagree"
            continue
        ids, first, last = set(), *edition["chapters"][key]["pdf"]
        for entry in record["entries"]:
            unit = entry["id"]
            if unit in seen:
                yield f"{unit}: entered twice"
            seen.add(unit)
            ids.add(unit)
            letters = KINDS[entry["kind"]] + ("n" if entry["kind"] == "example" else "")
            if not unit.startswith(tuple(f"{code}.{letter}{key}." for letter in letters)):
                yield f"{unit}: the name does not fit chapter {key} and kind {entry['kind']}"
            if not first <= entry["pdf"][0] <= entry["pdf"][1] <= last:
                yield f"{unit}: page outside chapter {key}"
            if "answer" in entry and not last < entry["answer"]["pdf"][0] <= entry["answer"]["pdf"][1] <= edition["pages"]:
                yield f"{unit}: answer page outside the back of the book"
            for atom, _ in entry_atoms(entry):
                if atom not in known:
                    yield f"{unit}: no atom named {atom}"
            if "record" in entry:
                if entry["record"] not in maps:
                    yield f"{unit}: no source map named {entry['record']}"
                recorded.add(entry["record"])
        # An entry for a clause is named after its unit, such as RG.t5.1.meet.
        expected = list(expected_units(code, record))
        for unit in expected:
            if unit not in ids and not any(i.startswith(unit + ".") for i in ids):
                yield f"{unit}: printed in chapter {key} but has no entry"
        for unit in ids:
            if unit[len(code) + 1] != "n" and not any(unit == u or unit.startswith(u + ".") for u in expected):
                yield f"{unit}: not among the labels expected in chapter {key}"
        answered = {e["id"].split(".")[2] for e in record["entries"] if "answer" in e}
        for number in record["expected"]["answers"]:
            if number not in answered:
                yield f"{code}.x{key}.{number}: the printed answer is not compared"
        counts = actual_counts(record)
        for field, count in edition["chapters"][key]["counts"].items():
            differs, explained = counts[field] != count, field in record.get("differences", {})
            if differs and not explained:
                yield f"{name}: {counts[field]} {field}, but edition.json counts {count}"
            if explained and not differs:
                yield f"{name}: the difference in {field} is explained but there is none"
        covered_maps |= {m for m in maps if maps[m] and first <= maps[m][0] <= last}
        open_units += [e["id"] for e in record["entries"] if e["status"] in ("partial", "missing")]
    for unit in sorted(covered_maps - recorded):
        yield f"{unit}: source map for an indexed chapter that no entry names"
    if (book / "gaps.json").exists():
        grouped = Counter(unit for row in load(book / "gaps.json") for unit in row["units"])
        for unit in open_units:
            if grouped[unit] != 1:
                yield f"{unit}: named {grouped[unit]} times in gaps.json instead of once"
        for unit in sorted(grouped.keys() - set(open_units)):
            yield f"{unit}: named in gaps.json but neither partial nor missing"


def actual_counts(record):
    expected = record["expected"]
    return dict(results=len(expected["results"]), examples=len(expected["examples"]),
                exercises=len(expected["exercises"]), answers=len(expected["answers"]),
                parts=sum(map(len, expected["exercises"].values())))


def source_maps(library, code):
    """The unit names of the source maps of one edition, with the first page each one starts on."""
    maps = {}
    for path in (library / "sources").glob(f"{code}.*.json"):
        row = load(path)["occurrences"].get(path.stem, {})
        maps[path.stem] = row.get("pdf")
    return maps


def lookup(key, library=LIB):
    """Entries for a unit of a book, or for an atom, with the reason the atom is named."""
    rows = []
    for book in sorted(p.parent for p in (library / "index").glob("*/edition.json")):
        for path, record in chapters(book):
            for entry in record["entries"]:
                reasons = sorted({why for atom, why in entry_atoms(entry) if atom == key})
                if reasons or key == entry["id"] or entry["id"].startswith(key + "."):
                    row = dict(page=path.relative_to(library.parent).with_suffix(".md").as_posix(), **entry)
                    rows.append(dict(row, named_as=reasons) if reasons else row)
    return rows


def label(code, entry):
    """RG.x5.11.a -> Exercise 5.11(a); a clause or an unnumbered unit has words instead."""
    letter, rest = entry["id"][len(code) + 1], entry["id"][len(code) + 2:].split(".")
    number, clause = ".".join(rest[:2]), rest[2:]
    if letter == "n":
        return f"{entry['kind'].capitalize()}, {' '.join(rest[1:]).replace('-', ' ')}"
    if letter == "x" and clause and len(clause[0]) <= 2:
        number, clause = f"{number}({clause[0]})", clause[1:]
    return f"{NAMES[letter]} {number}" + (f", {' '.join(clause).replace('-', ' ')}" if clause else "")


def cell(text):
    return text.replace("|", "\\|").replace("\n", " ")


def atom_link(key, known):
    atom = known[key]
    kind = atom["kind"].replace("-", " ")
    if atom["form"] in TASKS:
        kind += f", {TASKS[atom['form']]}"
    lean = {"certificate": ", Lean", "comment": ", Lean by comment", None: ""}[atom["lean"]]
    return f"[`{key}`](../../atoms/{atom['path'].parent.name}/{key}.yaml) ({kind}{lean})"


def evidence(entry, known, proofs):
    """The best Lean evidence on a matched atom or one of its proofs, witnesses or solutions."""
    levels = {known[k]["lean"] for a in entry["atoms"] for k in (a, *proofs[a])}
    return next((level for level in ("certificate", "comment") if level in levels), None)


def is_task(entry, known):
    return any(known[a]["kind"] == "problem" for a in entry["atoms"])


def route_text(entry, known):
    words = {"same": "Same route", "different": "Different route", "not-held": "Not held",
             "not-printed": "None printed"}
    out = []
    for field, title in (("proof", "Printed proof"), ("answer", "Printed answer")):
        if field in entry:
            row = entry[field]
            page = f" (PDF {row['pdf'][0]})" if field == "answer" else ""
            links = ", ".join(atom_link(a, known) for a in row.get("atoms", []))
            text = f"{title}{page}: {words[row['compare']].lower()}"
            out.append(text + (f", {links}" if links else "") + (f". {row['note'].rstrip('.')}" if "note" in row else "") + ".")
    return " ".join(out)


def page(edition, record, known, proofs):
    code, key = edition["code"], record["chapter"]
    info = edition["chapters"][key]
    heading = f"Appendix {key}" if key.isalpha() else f"Chapter {key}"
    status = Counter(e["status"] for e in record["entries"])
    total = len(record["entries"])
    lines = ["<!-- Generated by tools/book_index.py --write. Edit the JSON file beside it. -->",
             f"# {heading}: {info['title']}", "",
             f"[All chapters](README.md) · PDF pages {info['pdf'][0]}–{info['pdf'][1]}", "",
             f"{total} entries: {status['exact']} exact, {status['stronger']} from a stronger result, "
             f"{status['partial']} partial, {status['missing']} missing.", ""]
    for field, why in record.get("differences", {}).items():
        lines += [f"Count of {field}: {why}", ""]
    for title, kinds in (("Text", {"result", "example", "definition", "argument"}), ("Exercises", {"exercise"})):
        rows = [e for e in record["entries"] if e["kind"] in kinds]
        if not rows:
            continue
        lines += [f"## {title}", "", "| Place | PDF | Mathematics | Held | Atoms | Proof, answer and remarks |",
                  "|---|---|---|---|---|---|"]
        for e in rows:
            remarks = [route_text(e, known)]
            if "gap" in e:
                remarks.append(f"Gap: {e['gap']}")
            if "print" in e:
                fixed = ", ".join(atom_link(a, known) for a in e["print"].get("corrected", []))
                where = {"proof": ", in the proof", "answer": ", in the answer"}.get(e["print"].get("where"), "")
                remarks.append(f"In print ({e['print']['fault']}{where}): {e['print']['note']}" + (f" Corrected in {fixed}." if fixed else ""))
            if "record" in e:
                remarks.append(f"Source map: [{e['record']}](../../sources/{e['record']}.json).")
            remarks.append(e.get("note", ""))
            first, last = e["pdf"]
            where = str(first) if first == last else f"{first}–{last}"
            links = "<br>".join(atom_link(a, known) for a in e["atoms"])
            lines.append(f"| <a id=\"{e['id']}\"></a>{label(code, e)} | {where} | {cell(e['about'])} | {STATUS[e['status']]} "
                         f"| {links} | {cell(' '.join(r for r in remarks if r))} |")
        lines.append("")
    return "\n".join(lines)


def gap_page(edition, book, known):
    """What is left to write, grouped by hand, then what can be read off the entries."""
    rows = {e["id"]: (r["chapter"], e) for _, r in chapters(book) for e in r["entries"]}
    def place(unit):
        key, entry = rows[unit]
        return f"[{label(edition['code'], entry)}](chapter-{key}.md#{unit}) (ch. {key})"
    lines = ["<!-- Generated by tools/book_index.py --write from gaps.json and the chapters. -->",
             "# What the atoms do not hold", "", "[All chapters](README.md)", "",
             "## Mathematics to write", "",
             "Each row is one small obligation. It closes every unit it names.", "",
             "| Obligation | Units | What is missing |", "|---|---|---|"]
    for row in load(book / "gaps.json"):
        units = "<br>".join(place(u) for u in row["units"])
        missing = "<br>".join(cell(rows[u][1]["gap"]) for u in row["units"])
        lines.append(f"| {cell(row['obligation'])} | {units} | {missing} |")
    tasks = [u for u, (_, e) in rows.items() if e["kind"] == "exercise" and e["status"] in ("exact", "stronger")
             and not is_task(e, known)]
    lines += ["", "## Exercises we hold only as statements or examples", "",
              f"{len(tasks)} exercise parts whose mathematics is held, but which no problem atom sets.", "",
              "; ".join(place(u) for u in tasks) + "."]
    routes = [(u, f) for u, (_, e) in rows.items() for f in ("proof", "answer")
              if e.get(f, {}).get("compare") in ("different", "not-held")]
    lines += ["", "## Printed arguments we do not hold by the same route", "",
              "| Place | Printed | Ours |", "|---|---|---|"]
    for unit, field in routes:
        ours = rows[unit][1][field]
        links = ", ".join(atom_link(a, known) for a in ours.get("atoms", [])) or "none"
        lines.append(f"| {place(unit)} | {field} | {links} |")
    faults = [u for u, (_, e) in rows.items() if "print" in e]
    lines += ["", "## Faults in the printed mathematics", "",
              "| Place | Fault | What is wrong | Corrected in |", "|---|---|---|---|"]
    for unit in faults:
        fault = rows[unit][1]["print"]
        links = ", ".join(atom_link(a, known) for a in fault.get("corrected", [])) or "—"
        lines.append(f"| {place(unit)} | {fault['fault']}, {fault.get('where', 'claim')} | {cell(fault['note'])} | {links} |")
    return "\n".join(lines) + "\n"


def totals(book, known, proofs):
    """Counts of entries, never of accepted or reviewed mathematics."""
    result = {}
    for _, record in chapters(book):
        rows = record["entries"]
        exercises = [e for e in rows if e["kind"] == "exercise"]
        printed = [e for e in rows if e.get("proof", {}).get("compare") in ("same", "different", "not-held")]
        answers = [e for e in rows if "answer" in e]
        result[record["chapter"]] = dict(
            entries=len(rows), **{s: sum(e["status"] == s for e in rows) for s in STATUS},
            exercises=len(exercises), exercises_as_problems=sum(is_task(e, known) for e in exercises),
            printed_proofs=len(printed), same_route=sum(e["proof"]["compare"] == "same" for e in printed),
            answers=len(answers), same_answer=sum(e["answer"]["compare"] == "same" for e in answers),
            certificate=sum(evidence(e, known, proofs) == "certificate" for e in rows),
            lean_comment=sum(evidence(e, known, proofs) == "comment" for e in rows), faults=sum("print" in e for e in rows))
    return result


def overview(edition, counts):
    head = ("| Chapter | Entries | Exact | Stronger | Partial | Missing | Exercise parts with a problem atom "
            "| Printed proofs held by the same route | Printed answers held by the same route | Entries with a linked Lean certificate | Entries with Lean named only in a comment | Faults in print |")
    lines = [head, "|" + "---|" * 12]
    def row(name, c):
        return (f"| {name} | {c['entries']} | {c['exact']} | {c['stronger']} | {c['partial']} | {c['missing']} "
                f"| {c['exercises_as_problems']} of {c['exercises']} | {c['same_route']} of {c['printed_proofs']} "
                f"| {c['same_answer']} of {c['answers']} | {c['certificate']} of {c['entries']} | {c['lean_comment']} of {c['entries']} | {c['faults']} |")
    for key, info in edition["chapters"].items():
        name = f"{'Appendix ' if key.isalpha() else ''}{key}. {info['title']}" if key.isdigit() else f"Appendix {key}. {info['title']}"
        lines.append(row(f"[{name}](chapter-{key}.md)", counts[key]) if key in counts
                     else f"| {name} | not indexed yet |" + " |" * 10)
    if counts:
        total = Counter()
        for c in counts.values():
            total.update(c)
        lines.append(row("**Indexed so far**" if len(counts) < len(edition["chapters"]) else "**Whole book**", total))
    return "\n".join(lines)


def generated(book, known, proofs):
    """Generated file contents. README.md keeps its own prose around the table."""
    edition = load(book / "edition.json")
    for path, record in chapters(book):
        yield path.with_suffix(".md"), page(edition, record, known, proofs)
    if (book / "gaps.json").exists():
        yield book / "gaps.md", gap_page(edition, book, known)
    readme = book / "README.md"
    text = readme.read_text(encoding="utf-8")
    table = overview(edition, totals(book, known, proofs))
    start, end = "<!-- table -->", "<!-- /table -->"
    before, rest = text.split(start)
    yield readme, f"{before}{start}\n{table}\n{end}{rest.split(end)[1]}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    for name in ("check", "write", "summary", "gaps"):
        mode.add_argument(f"--{name}", action="store_true")
    args = parser.parse_args()
    known, proofs = atoms(LIB)
    failed, report = False, {}
    for edition in sorted((LIB / "index").glob("*/edition.json")):
        book = edition.parent
        faults = list(errors(book, known, source_maps(LIB, load(edition)["code"])))
        for fault in faults:
            print(fault)
        if faults:
            failed = True
            continue
        if args.summary:
            report[book.name] = totals(book, known, proofs)
        elif args.gaps:
            report[book.name] = [e for _, r in chapters(book) for e in r["entries"]
                                 if e["status"] in ("partial", "missing") or "print" in e]
        else:
            for path, text in generated(book, known, proofs):
                if args.write:
                    path.write_text(text, encoding="utf-8")
                elif not path.exists() or path.read_text(encoding="utf-8") != text:
                    failed = True
                    print(f"{path.relative_to(ROOT)}: out of date, run python3 tools/book_index.py --write")
    if args.summary or args.gaps:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
