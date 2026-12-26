#!/usr/bin/env python3
"""Check the questions of the placement, library/placement/*.yaml, and the steps from one reading further,
library/placement/steps/*.yaml, and the paths of library/paths. The form is in the README there.

    python3 tools/placement.py            # errors, and the readings with fewer than two questions
"""
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
LOAD = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
ASKABLE = {"choice", "table", "number"}
# Words of a question that speak of its own page.
LEANS = re.compile(r"\b(above|earlier|in this section|this proof|the (first|second) proof|as stated|opening example)\b", re.I)
SPEAKS_OF = {"permutations": re.compile(r"\\,\s*\d.*?\)|\b[SA]_\{?[1-9]"), "determinants": re.compile(r"GL_")}


def load(path):
    return yaml.load(path.read_text(encoding="utf-8"), LOAD)


def plan(root):
    """Every designed reading as `inquiry/reading`, with the readings it needs and the page that is written."""
    out = {}
    for f in sorted((root / "docs/proposals/levels/designs").glob("*.yaml")):
        for r in load(f)["readings"]:
            needs = [n if "/" in n else f"{f.stem}/{n}" for n in r.get("needs") or {}]
            out[f"{f.stem}/{r['id']}"] = {"needs": needs, "exists": r.get("exists"), "atoms": r.get("atoms") or []}
    return out


def drills(root):
    out = {}
    for f in sorted((root / "library/drills").glob("*.yaml")):
        for pile in load(f).get("piles", []) if f.stem != "background" else []:
            out.update({i["id"]: i for i in pile["items"] if "id" in i})
    return out


def check(root=ROOT):
    """The errors, and the readings that have only one question."""
    errors, thin = [], []
    readings, known = plan(root), drills(root)
    background = set(load(root / "library/drills/background.yaml"))
    files = {f.name: load(f)["readings"] for f in sorted((root / "library/placement").glob("*.yaml"))}
    everywhere = [r for asked in files.values() for r in asked]
    errors += [f"{r}: in two files" for r in sorted({r for r in everywhere if everywhere.count(r) > 1})]
    seen = {}
    for asked in files.values():
        for r, questions in asked.items():
            if r not in readings:
                errors.append(f"{r}: the plan has no such reading")
                continue
            for n in readings[r]["needs"]:
                if n not in everywhere:
                    errors.append(f"{r}: needs {n}, which has no questions")
            if len(questions) < 2:
                thin.append(r)
            for q in questions:
                kind = [k for k in ("drill", "check") if k in q]
                if len(kind) != 1 or set(q) - {"drill", "check", "say", "needs"}:
                    errors.append(f"{r}: an entry has a drill or a check, and at most say and needs")
                    continue
                name = q[kind[0]]
                if name in seen:
                    errors.append(f"{r}: {name} is asked for {seen[name]} too")
                seen[name] = r
                if kind == ["drill"]:
                    c = known.get(name)
                    needs = set(q.get("needs", [])) | (set(c["marks"]["needs"]) if c else set())
                    if c and c["form"] == "make":
                        errors.append(f"{r}: {name} has no single right answer to keep")
                else:
                    page, _, number = name.rpartition(".")
                    path = root / f"library/developments/{page}/checks/{number}.yaml"
                    c = load(path) if path.is_file() else None
                    needs = set(q.get("needs", []))
                    if c and c["form"] not in ASKABLE:
                        errors.append(f"{r}: {name} is a {c['form']}, which the placement cannot ask")
                    if page != readings[r]["exists"]:
                        errors.append(f"{r}: {name} belongs to another reading")
                if not c:
                    errors.append(f"{r}: no {kind[0]} {name}")
                    continue
                if (c.get("lean") or {}).get("status") != "certified":
                    errors.append(f"{r}: the key of {name} is not certified")
                for b in needs - background:
                    errors.append(f"{r}: {b} is not in background.yaml")
                words = c["question"] + "".join(str(c.get(k, "")) for k in ("options", "rows", c["form"]))
                if LEANS.search(c["question"]) and "say" not in q:
                    errors.append(f"{r}: the question of {name} leans on its page")
                for b, sign in SPEAKS_OF.items():
                    if sign.search(words) and b not in needs:
                        errors.append(f"{r}: {name} speaks of {b}, which is not among its needs")
                if q.get("say", "").count("$") % 2:
                    errors.append(f"{r}: odd number of dollar signs before {name}")
    return errors, thin


def linked(root, reading, atom):
    """Whether a typed link or a reference joins the atom and a statement of the reading, in either direction."""
    def ends(a):
        path = next((root / "library/atoms").glob(f"*/{a}.yaml"), None)
        y = load(path) if path else {}
        return {r["target"] for r in y.get("relations") or []} | set(y.get("references") or [])
    return bool(ends(atom) & set(reading["atoms"])) or any(atom in ends(a) for a in reading["atoms"])


def shown(root, reading, atom):
    """Whether the page of the reading, if it is written, names the atom."""
    page = root / "library/developments" / f"{reading['exists']}.md"
    return bool(reading["exists"]) and re.search(rf"(?<![\w.-]){re.escape(atom)}(?![\w-])", page.read_text()) is not None


def check_steps(root=ROOT):
    """The errors, and the steps that a page written since has made superfluous. The site leaves those out."""
    errors, stale = [], []
    readings, background = plan(root), set(load(root / "library/drills/background.yaml"))
    asked = {r for f in (root / "library/placement").glob("*.yaml") for r in load(f)["readings"]}
    seen = set()
    for f in sorted((root / "library/placement/steps").glob("*.yaml")):
        kinds = load(f)
        for k in set(kinds) - {"deepen", "expand"}:
            errors.append(f"steps/{f.name}: {k} is no kind of step")
        for kind in ("deepen", "expand"):
            for r, steps in kinds.get(kind, {}).items():
                for n in [r, *(a for s in steps for a in s.get("after", []))]:
                    if n not in asked:
                        errors.append(f"{r}: {n} has no questions, so nobody can be known to have it")
                for s in steps:
                    to = s.get("to", "")
                    if set(s) - {"to", "ask", "why", "in", "after", "needs"} or not s.get("why"):
                        errors.append(f"{r}: the step to {to} has a to and a why, and at most ask, in, after and needs")
                    if to in seen:
                        errors.append(f"{r}: there are two steps to {to}")
                    seen.add(to)
                    if "/" in to:
                        if not readings.get(to, {}).get("exists"):
                            errors.append(f"{r}: {to} is not a written reading of the plan")
                    elif not s.get("ask") or (kind == "expand") != ("in" in s):
                        errors.append(f"{r}: the step to {to} needs its question, and a subject exactly when it leads to another")
                    elif r in readings and shown(root, readings[r], to):
                        stale.append(f"{r} to {to}")
                    elif r in readings and not linked(root, readings[r], to):
                        errors.append(f"{r}: no link of the library joins it and {to}")
                    words = s.get("ask", "") + " " + s.get("why", "")
                    if s.get("ask", "").count("$") % 2 or s.get("why", "").count("$") % 2:
                        errors.append(f"{r}: odd number of dollar signs in the step to {to}")
                    for b in set(s.get("needs", [])) - background:
                        errors.append(f"{r}: {b} is not in background.yaml")
                    if SPEAKS_OF["permutations"].search(words) and "permutations" not in s.get("needs", []):
                        errors.append(f"{r}: the step to {to} speaks of permutations, which are not among its needs")
    return errors, stale


def check_paths(root=ROOT):
    """The errors in library/paths/ideas.yaml."""
    errors = []
    file = load(root / "library/paths/ideas.yaml")
    asked = {r for f in (root / "library/placement").glob("*.yaml") for r in load(f)["readings"]}
    names = [p.get("id") for p in file["paths"]]
    for p in file["paths"]:
        if names.count(p["id"]) > 1:
            errors.append(f"paths: there are two called {p['id']}")
        if set(p) != {"id", "title", "question", "about", "for", "stations"}:
            errors.append(f"paths: {p['id']} has an id, title, question, about, for and stations")
            continue
        for b in set(p["for"]) - set(file["backgrounds"]):
            errors.append(f"paths: {p['id']} speaks to {b}, which is not among the backgrounds")
        for s in p["stations"]:
            if set(s) != {"title", "read", "why"} or not s["read"]:
                errors.append(f"paths: a station of {p['id']} has a title, readings and a why")
                continue
            for r in s["read"]:
                if r not in asked:
                    errors.append(f"paths: {p['id']}: {r} has no questions, so nobody can be known to have it")
        for text in [p["title"], p["question"], p["about"], *p["for"].values(), *(s.get(k, "") for s in p["stations"] for k in ("title", "why"))]:
            if text.count("$") % 2:
                errors.append(f"paths: {p['id']}: odd number of dollar signs in {text[:40]}")
    return errors


def main():
    errors, thin = check()
    wrong, stale = check_steps()
    errors += wrong + check_paths()
    for e in errors:
        print("error:", e)
    if thin:
        print("one question only:", ", ".join(thin))
    if stale:
        print("steps that the reading itself shows by now, left out by the site:", ", ".join(stale))
    if errors:
        raise SystemExit(f"{len(errors)} errors")
    print("The questions and the steps of the placement, and the paths, are in order.")


if __name__ == "__main__":
    sys.exit(main())
