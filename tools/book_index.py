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

from source import unique

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"
KINDS = {"result": "tcl", "example": "enc", "exercise": "x", "definition": "dn", "argument": "n", "question": "n", "remark": "n"}
NAMES = {"t": "Result", "e": "Example", "x": "Exercise", "d": "Definition", "c": "Category"}
LABELS = {"results": "t", "examples": "e", "definitions": "d", "categories": "c"}
STATUS = {"exact": "Exact", "stronger": "From a stronger result", "partial": "Partial", "missing": "**Missing**"}
TASKS = {"order-lines": "order the lines", "fill-step": "fill the step", "true-false": "true or false",
         "find-flaw": "find the flaw", "example-hunt": "find an example"}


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


def numbered_through(edition):
    """Whether the numbers run through the whole book, not chapter by chapter."""
    return edition.get("numbering") == "book"


def chapters(book):
    """Every chapter record of one book, in the order of the book."""
    paths = [p for p in book.glob("chapter-*.json")]
    return [(p, load(p)) for p in sorted(paths, key=lambda p: order(p.stem[8:]))]


def entry_atoms(entry):
    """Every atom an entry links, with the reason for the link."""
    for key in entry["atoms"]:
        yield key, "match"
    for field in ("proof", "answer", "question"):
        for key in entry.get(field, {}).get("atoms", []):
            yield key, field
    for key in entry.get("print", {}).get("corrected", []):
        yield key, "correction"


def expected_units(code, record):
    """The printed labels that must have an entry."""
    expected = record["expected"]
    for field, letter in LABELS.items():
        for label in expected.get(field, []):
            unit = f"{code}.{letter}{label}"
            yield record.get("aliases", {}).get(label, unit) if field == "results" else unit
    for number, parts in expected["exercises"].items():
        base = f"{code}.x{record['chapter']}.{number}"
        yield from [f"{base}.{p}" for p in parts] or [base]


def errors(book, known, maps):
    """Plain sentences, one for each fault in one book's index."""
    shape = load(ROOT / "schema/book-index.schema.json")
    schema = Draft202012Validator(shape)
    edition = load(book / "edition.json")
    code = edition["code"]
    seen, recorded = set(), set()
    covered_maps, open_units = set(), []
    for path, record in chapters(book):
        name = path.stem
        malformed = list(schema.iter_errors(record))
        if malformed:
            yield from (f"{name}: {fault.json_path}: {fault.message[:200]}" for fault in malformed)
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
            # Where the numbers run through, expected says which chapter prints a label.
            whole = numbered_through(edition)
            prefixes = tuple(f"{code}.{letter}" + ("" if whole and letter != "n" else f"{key}.")
                             for letter in KINDS[entry["kind"]])
            if not unit.startswith(prefixes) and unit not in edition.get("exceptions", {}).get(key, []):
                yield f"{unit}: the name does not fit chapter {key} and kind {entry['kind']}"
            if not first <= entry["pdf"][0] <= entry["pdf"][1] <= last:
                yield f"{unit}: page outside chapter {key}"
            if "answer" in entry and edition.get("inline_answers"):
                if not first <= entry["answer"]["pdf"][0] <= entry["answer"]["pdf"][1] <= last:
                    yield f"{unit}: answer page outside chapter {key}"
            elif "answer" in entry and not last < entry["answer"]["pdf"][0] <= entry["answer"]["pdf"][1] <= edition["pages"]:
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
        for entry in record["entries"]:
            if "answer" in entry and "note" not in entry["answer"] and "note" not in entry \
                    and entry["id"].split(".")[2] not in record["expected"]["answers"]:
                yield f"{entry['id']}: no answer carries this number, so a note must say where it is"
            if entry.get("task") == "set" and entry["status"] in ("partial", "missing"):
                yield f"{entry['id']}: an exercise held only in part cannot be set in full"
            if entry.get("question", {}).get("state") == "set" and entry["status"] in ("partial", "missing"):
                yield f"{entry['id']}: a question on mathematics held only in part cannot be set in full"
        for number in record["expected"]["answers"]:
            if number not in answered:
                yield f"{code}.x{key}.{number}: the printed answer is not compared"
        counts = actual_counts(record)
        for field, count in edition["chapters"][key]["counts"].items():
            if field not in counts:
                yield f"{name}: edition.json counts {field}, which the chapter does not list"
                continue
            differs, explained = counts[field] != count, field in record.get("differences", {})
            if differs and not explained:
                yield f"{name}: {counts[field]} {field}, but edition.json counts {count}"
            if explained and not differs:
                yield f"{name}: the difference in {field} is explained but there is none"
        covered_maps |= {m for m in maps if maps[m] and first <= maps[m][0] <= last}
        open_units += [e["id"] for e in record["entries"] if e["status"] in ("partial", "missing")]
    for key in edition["chapters"]:
        if not (book / f"chapter-{key}.json").exists():
            yield f"chapter-{key}: no such file"
    for unit in sorted(covered_maps - recorded):
        yield f"{unit}: source map for an indexed chapter that no entry names"
    if (book / "gaps.json").exists():
        groups = load(book / "gaps.json")
        malformed = list(Draft202012Validator({**shape["$defs"]["gaps"], "$defs": shape["$defs"]}).iter_errors(groups))
        if malformed:
            yield from (f"gaps: {fault.json_path}: {fault.message[:200]}" for fault in malformed)
            return
        grouped = Counter(unit for row in groups for unit in row["units"])
        for unit in open_units:
            if grouped[unit] != 1:
                yield f"{unit}: named {grouped[unit]} times in gaps.json instead of once"
        for unit in sorted(grouped.keys() - set(open_units)):
            yield f"{unit}: named in gaps.json but neither partial nor missing"


def actual_counts(record):
    expected = record["expected"]
    return dict({field: len(expected[field]) for field in LABELS if field in expected},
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
    """Entries for a unit of a book, or for an atom, with the reason the atom is named.

    A unit such as RG.x5.11 stands for all its parts. A bare chapter or book does not."""
    whole = key.count(".") >= 2
    rows = []
    for book in sorted(p.parent for p in (library / "index").glob("*/edition.json")):
        for path, record in chapters(book):
            for entry in record["entries"]:
                reasons = sorted({why for atom, why in entry_atoms(entry) if atom == key})
                if reasons or key == entry["id"] or (whole and entry["id"].startswith(key + ".")):
                    row = dict(page=path.relative_to(library.parent).with_suffix(".md").as_posix(), **entry)
                    rows.append(dict(row, named_as=reasons) if reasons else row)
    return rows


def label(edition, entry):
    """RG.x5.11.a -> Exercise 5.11(a); a clause or an unnumbered unit has words instead."""
    code, names = edition["code"], NAMES | edition.get("names", {})
    letter, rest = entry["id"][len(code) + 1], entry["id"][len(code) + 2:].split(".")
    if numbered_through(edition):
        # S.t16.2.epi -> Theorem 16(2), epi; S.d3-star -> Definition 3*; S.n21.1.notation -> §21.1, notation
        if letter == "n":
            return f"§{rest[0]}.{rest[1]}, {' '.join(rest[2:]).replace('-', ' ')}"
        parts = "".join(f"({p})" if p.isdigit() else f", {p.replace('-', ' ')}" for p in rest[1:])
        return f"{names[letter]} {'C' if letter == 'c' else ''}{rest[0].replace('-star', '*')}{parts}"
    number, clause = ".".join(rest[:2]), rest[2:]
    if letter == "n":
        return f"{entry['kind'].capitalize()}, {' '.join(rest[1:]).replace('-', ' ')}"
    if letter == "x" and clause and len(clause[0]) <= 2:
        number, clause = f"{number}({clause[0]})", clause[1:]
    return f"{names[letter]} {number}" + (f", {' '.join(clause).replace('-', ' ')}" if clause else "")


def pages(edition, span):
    """Physical pages, then the printed numbers, which fall behind where blank pages were dropped."""
    def printed(page):
        if str(page) in edition.get("folios", {}):
            return edition["folios"][str(page)]
        return page - max((row for row in edition["printed"] if row[0] <= page), key=lambda row: row[0])[1]
    def show(first, last):
        return str(first) if first == last else f"{first}–{last}"
    return f"{show(*span)} ({show(*map(printed, span))})"


# GitHub's Markdown reads these as escapes before the formula reaches MathJax.
ESCAPES = {r"\,": r"\thinspace ", r"\;": r"\thickspace ", r"\{": r"\lbrace ", r"\}": r"\rbrace "}


def cell(text):
    for escape, word in ESCAPES.items():
        text = text.replace(escape, word)
    return text.replace("|", "\\|").replace("\n", " ")


def atom_link(key, known):
    atom = known[key]
    kind = atom["kind"].replace("-", " ")
    if atom["form"] in TASKS:
        kind += f", {TASKS[atom['form']]}"
    lean = {"certificate": ", Lean", "comment": ", Lean by comment", None: ""}[atom["lean"]]
    return f"[`{key}`](../../atoms/{atom['path'].parent.name}/{key}.yaml) ({kind}{lean})"


def evidence(entry, known, proofs):
    """The best Lean evidence on the closest match or one of its proofs, witnesses or solutions."""
    levels = {known[k]["lean"] for a in entry["atoms"][:1] for k in (a, *proofs[a])}
    return next((level for level in ("certificate", "comment") if level in levels), None)


def route_text(edition, entry, known):
    words = {"same": "Same route", "different": "Different route", "not-held": "Not held",
             "pending": "Comparison pending", "not-printed": "None printed"}
    out = []
    for field, title in (("proof", "Printed proof"), ("answer", "Printed answer")):
        if field in entry:
            row = entry[field]
            page = f" (PDF {pages(edition, row['pdf'])})" if field == "answer" else ""
            links = ", ".join(atom_link(a, known) for a in row.get("atoms", []))
            text = f"{title}{page}: {words[row['compare']].lower()}"
            out.append(text + (f", {links}" if links else "") + (f". {row['note'].rstrip('.')}" if "note" in row else "") + ".")
    return " ".join(out)


def page(edition, record, known, proofs):
    key = record["chapter"]
    info = edition["chapters"][key]
    heading = f"Appendix {key}" if key.isalpha() else f"Chapter {key}"
    heading = info.get("heading", heading)
    status = Counter(e["status"] for e in record["entries"])
    total = len(record["entries"])
    lines = ["<!-- Generated by tools/book_index.py --write. Edit the JSON file beside it. -->",
             f"# {heading}: {info['title']}", "",
             f"[All chapters](README.md) · PDF pages {pages(edition, info['pdf'])}", "",
             f"{total} entries: {status['exact']} exact, {status['stronger']} from a stronger result, "
             f"{status['partial']} partial, {status['missing']} missing.", ""]
    for field, why in record.get("differences", {}).items():
        lines += [f"Count of {field}: {why}", ""]
    for title, kinds in (("Text", {"result", "example", "definition", "argument", "question", "remark"}), ("Exercises", {"exercise"})):
        rows = [e for e in record["entries"] if e["kind"] in kinds]
        if not rows:
            continue
        lines += [f"## {title}", "", "| Place | PDF (printed) | Mathematics | Held | Atoms | Proof, answer and remarks |",
                  "|---|---|---|---|---|---|"]
        for e in rows:
            remarks = [route_text(edition, e, known)]
            if e.get("task") == "part":
                remarks.append(f"**Task set in part:** {cell(e.get('task_note', 'our problem asks for less.'))}")
            if "question" in e:
                asked = e["question"]
                asking = ", ".join(atom_link(a, known) for a in asked.get("atoms", []))
                remarks.append({"set": "Question to the reader: set", "part": "**Question to the reader:** set in part",
                                "none": "**Question to the reader:** not set"}[asked["state"]]
                               + (f" by {asking}" if asking else "") + (f". {cell(asked['note'].rstrip('.'))}" if "note" in asked else "") + ".")
            if "gap" in e and e["gap"] != e["about"]:
                remarks.append(f"Gap: {e['gap']}")
            if "print" in e:
                fixed = ", ".join(atom_link(a, known) for a in e["print"].get("corrected", []))
                where = {"proof": ", in the proof", "answer": ", in the answer"}.get(e["print"].get("where"), "")
                remarks.append(f"In print ({e['print']['fault']}{where}): {e['print']['note']}" + (f" Corrected in {fixed}." if fixed else ""))
            if "record" in e:
                remarks.append(f"Source map: [{e['record']}](../../sources/{e['record']}.json).")
            if "ticket" in e:
                remarks.append(f"#{e['ticket']}.")
            remarks.append(e.get("note", ""))
            links = "<br>".join(atom_link(a, known) for a in e["atoms"])
            lines.append(f"| <a id=\"{e['id']}\"></a>{label(edition, e)} | {pages(edition, e['pdf'])} | {cell(e['about'])} | {STATUS[e['status']]} "
                         f"| {links} | {cell(' '.join(r for r in remarks if r))} |")
        lines.append("")
    return "\n".join(lines)


def gap_page(edition, book, known):
    """What is left to write, grouped by hand, then what can be read off the entries."""
    rows = {e["id"]: (r["chapter"], e) for _, r in chapters(book) for e in r["entries"]}
    def place(unit):
        key, entry = rows[unit]
        ticket = entry.get("ticket")
        prefix = f"#{ticket} " if ticket else ""
        return f"{prefix}[{label(edition, entry)}](chapter-{key}.md#{unit}) (ch. {key})"
    lines = ["<!-- Generated by tools/book_index.py --write from gaps.json and the chapters. -->",
             "# What the atoms do not hold", "", "[All chapters](README.md)", "",
             "## Mathematics held only in part, or missing", "",
             "Each row is one small obligation. It closes every unit it names.", "",
             "| Obligation | Units | What is missing |", "|---|---|---|"]
    for row in load(book / "gaps.json"):
        units = "<br>".join(place(u) for u in row["units"])
        missing = "<br>".join(cell(rows[u][1]["gap"]) for u in row["units"])
        lines.append(f"| {cell(row['obligation'])} | {units} | {missing} |")
    for task, title, what in (
            ("none", "Exercises we hold only as statements or examples", "whose mathematics is held, but which no problem atom sets"),
            ("part", "Exercises our problems set only in part", "whose mathematics is held, where our problem asks for one step, "
             "one direction, a special case or the order of given lines")):
        tasks = [u for u, (_, e) in rows.items() if e.get("task") == task and e["status"] in ("exact", "stronger")]
        if not any("task" in e for _, e in rows.values()):
            continue
        lines += ["", f"## {title}", "", f"{len(tasks)} exercise parts {what}.", "", "; ".join(map(place, tasks)) + "."]
    asked = [u for u, (_, e) in rows.items() if e.get("question", {}).get("state") in ("none", "part")]
    if asked:
        lines += ["", "## Questions to the reader that no problem atom sets in full", "",
                  f"{len(asked)} questions.", "", "; ".join(map(place, asked)) + "."]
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
    """Counts of entries, never of accepted or reviewed mathematics. A pair is a count and what it is out of."""
    result = {}
    for _, record in chapters(book):
        rows = record["entries"]
        exercises = [e for e in rows if e["kind"] == "exercise"]
        printed = [e["proof"] for e in rows if e.get("proof", {}).get("compare", "not-printed") not in ("not-printed", "pending")]
        questions = [e["question"]["state"] for e in rows if "question" in e]
        answers = [e["answer"] for e in rows if "answer" in e and e["answer"]["compare"] != "pending"]
        lean = Counter(evidence(e, known, proofs) for e in rows)
        result[record["chapter"]] = dict(
            entries=len(rows), **{s: sum(e["status"] == s for e in rows) for s in STATUS},
            exercises_set=[sum(e["task"] == "set" for e in exercises), len(exercises)],
            questions_set=[questions.count("set"), len(questions)],
            same_proof=[sum(p["compare"] == "same" for p in printed), len(printed)],
            same_answer=[sum(a["compare"] == "same" for a in answers), len(answers)],
            lean_certificate=[lean["certificate"], len(rows)], lean_comment=[lean["comment"], len(rows)],
            faults=sum("print" in e for e in rows))
    return result


COLUMNS = {"entries": "Entries", "exact": "Exact", "stronger": "Stronger", "partial": "Partial", "missing": "Missing",
           "exercises_set": "Exercise parts that a problem atom sets",
           "questions_set": "Questions to the reader that a problem atom sets",
           "same_proof": "Printed proofs held by the same route",
           "same_answer": "Printed answers held by the same route",
           "lean_certificate": "Closest match has a linked Lean certificate",
           "lean_comment": "Closest match has Lean named only in a comment",
           "faults": "Faults in print"}


def overview(edition, counts):
    whole = {c: [sum(x) for x in zip(*(n[c] for n in counts.values()))] if isinstance(next(iter(counts.values()))[c], list)
             else sum(n[c] for n in counts.values()) for c in COLUMNS}
    # A book without exercises, or without questions, has no column for them.
    columns = {c: title for c, title in COLUMNS.items() if not isinstance(whole[c], list) or whole[c][1]}
    lines = ["| Chapter | " + " | ".join(columns.values()) + " |", "|---|" + "---|" * len(columns)]
    def row(name, count):
        cells = (" of ".join(map(str, v)) if isinstance(v, list) else str(v) for v in map(count.get, columns))
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    for key, info in edition["chapters"].items():
        name = f"{key}. {info['title']}" if key.isdigit() else f"Appendix {key}. {info['title']}"
        name = info.get("heading", name)
        row(f"[{name}](chapter-{key}.md)", counts[key])
    later = edition.get("unindexed", [])
    row("**Chapters indexed**" if later else "**Whole book**", whole)
    for part in later:
        lines.append(f"| {part['title']}, PDF {pages(edition, part['pdf'])} | " + " | ".join(["not indexed"] + [""] * (len(columns) - 1)) + " |")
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
