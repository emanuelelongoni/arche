#!/usr/bin/env python3
"""What is online without a finished review or a proof in Lean: every text and entry, and what the next release would mend.

    python3 tools/desk/verify.py <file> [<online> <next>]

Reads the commits in git, and Astra's records and reviews from GitHub. `next` is the working branch: what it has corrected
goes online with the next release. The facts about a commit never change, so they are kept beside <file>, by commit. The
result belongs to the owner's computer. The repository is public, so it is never committed.
"""
import collections
import datetime
import json
import multiprocessing
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import astra  # noqa: E402
import astra_work  # noqa: E402
import open_questions  # noqa: E402
import single  # noqa: E402

FORM = 2  # one more whenever `facts` gives something else, so that no old facts are taken for new ones
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
CLAIMS = ("statement", "refuted-claim", "proof", "solution", "witness", "example")  # as in tools/release_tree.py
TEXTS = ("reading", "inquiry", "page", "treatise", "subject", "arc", "atlas", "guide", "story")
TRUST = re.compile(r"\btrust=\"[^\"]*\"|\{T\d*:[^}]*|\bon trust\b", re.I)
PAPER = re.compile(r"ar[xX]iv(?:\.org/(?:abs|pdf)/|[:\s]\s*)(2[56]\d\d\.\d{4,5})")  # papers of 2025 and 2026
NARROW = re.compile(r"\b(?:is|are) not (?:proved|covered|included|formalised|formalized|certified|part of)|\bleft out\b|\bleaves out\b|\bnot formalised\b|\bomit(?:s|ted)\b|\bonly the (?:first|second|forward|finite)", re.I)
SAME = {"Group theory": "Groups", "Ring theory": "Rings", "Categories": "Category theory", "Logic": "Logic and sets", "Universal algebra": "Algebras", "Number theory": "Numbers"}  # as in collect.py
FIRST_DAY = datetime.date(2026, 12, 25)


def certificates(path, text):
    """(claims with a proof in Lean, claims without) of one file. An entry of mathematics.yaml without `lean` has none. What a
    treatise takes on trust (T1, T2, …) stands in its certificates too, and is counted as that."""
    if path.endswith(".json"):
        proved = [bool(c.get("theorems")) for c in json.loads(text) if not re.fullmatch(r"T\d*", c["mark"])]
        return sum(proved), len(proved) - sum(proved)
    good = bad = 0
    todo = [yaml.load(text, LOADER)]
    while todo:
        x = todo.pop()
        if isinstance(x, dict):
            told = x.get("lean")
            if isinstance(told, dict) and "status" in told:
                good += told["status"] == "certified"
                bad += told["status"] != "certified"
            elif path.endswith("mathematics.yaml") and "claim" in x and "id" in x:
                bad += 1
            todo += x.values()
        elif isinstance(x, list):
            todo += x
    return good, bad


def away(ref):
    """What belongs to a subject that the site does not show for now (web/lib/subjectKeys.ts)."""
    text = astra.git("show", f"{ref}:web/lib/subjectKeys.ts", fails=True)
    lists = [set(re.findall(r'"([\w-]+)"', m[1])) if (m := re.search(rf"^const {name} = \[(.*?)\]", text, re.M)) else set() for name in ("AWAY", "FAMILIES")]
    def gone(name):
        name = re.sub(r"^(?:x|dev)\.", "", name).replace(".", "-", 1)
        return name.split("-")[0] in lists[0] or any(name == f or name.startswith(f"{f}.") for f in lists[1])
    return gone


def facts(ref):
    """Everything that one commit says by itself, whoever has read it."""
    astra.blobs.clear()  # each process has its own pipe to git
    tree, gone, show = astra.Tree(ref), away(ref), lambda path: astra.shown(f"{ref}:{path}")
    folder = "docs/proposals/levels"
    subject, titles, inquiry = {}, {}, {}
    for path in tree.files:
        if path.startswith(f"{folder}/units/") and path.endswith(".yaml"):
            unit = yaml.load(tree.read(path), LOADER)
            subject |= {i["id"]: unit["title"] for t in unit.get("treatises", []) for i in t["inquiries"]}
        elif path.startswith(f"{folder}/designs/") and path.endswith(".yaml"):
            design = yaml.load(tree.read(path), LOADER)
            titles[Path(path).stem] = design.get("title")
            inquiry |= {r["exists"]: Path(path).stem for r in design.get("readings") or [] if r.get("exists")}
    names = json.loads(show("web/data/subjects.json"))
    keys = {s["key"]: s["title"] for s in names["subjects"]}
    days = re.search(r"PLAN: PostId\[\] = \[(.*?)\]", show("web/lib/days/days.ts"), re.S)
    plan = re.findall(r'"(\w+)"', days[1]) if days else []

    def field(name):
        key = name.removeprefix("x.").split(".")[0]
        said = keys.get(names["under"].get(key, key), key)
        return SAME.get(said, said)

    def called(text, other):
        found = re.search(r"^(?:title|question|name): *(.+)$|^\s*title=(\".+\")$", text, re.M)
        return (found[1] or found[2]).strip("\"'") if found else other

    # the entries of the library
    body = {n: tree.read(p) for n, p in tree.atoms.items() if not gone(n)}
    kind = {n: astra_work.field("kind", t) for n, t in body.items()}
    sure = set()
    for n, t in body.items():
        if re.search(r"^lean:", t, re.M):
            sure |= {n, astra_work.target_of(t) or n}
    family = {n: tree.atoms[n].split("/")[2] for n in body}
    entries, narrow = [], []
    for n, t in body.items():
        if kind[n] in CLAIMS and n not in sure:
            entries.append({"id": n, "kind": kind[n], "family": family[n], "title": called(t, n)})
        if m := re.search(r"^lean:.*\n((?:[ -].*\n?)*)", t, re.M):
            said = " ".join(m[1].split())
            if hit := NARROW.search(said):
                narrow.append({"id": n, "family": family[n], "scope": said[max(0, hit.start() - 120):hit.end() + 160]})

    units = set(tree.units())
    owner = {p: u for u in units for p in tree.parts(u)}
    opens = [{"text": owner.get(p) or (f"atom:{Path(p).stem}" if "/atoms/" in p else p), "line": k, "sentence": s[:500]}
             for p, t in open_questions.texts(ref).items() if not gone(Path(p).stem) for k, s, _ in open_questions.sentences(t)]
    for n, t in body.items():
        for paper in sorted(set(PAPER.findall(t))):
            opens.append({"text": f"atom:{n}", "line": t[:t.index(paper)].count("\n") + 1, "sentence": f"Cites the recent paper arXiv {paper}. Its mathematics was not checked here."})
    asks = collections.Counter(o["text"] for o in opens)

    # the texts
    chapters = {f"inquiry:{m[1]}" for p in tree.files if (m := re.fullmatch(r"library/inquiries/([\w-]+)/text\.md", p))}
    ids = {n for n in kind if kind[n] in ("statement", "refuted-claim", "proof")}
    rows = {}
    for unit in sorted(units):
        k, name = unit.split(":")
        if gone(name) or k == "inquiry" and unit not in chapters:
            continue  # the notes of an inquiry without a page: no reader sees them
        if k not in TEXTS and not (k in ("drills", "family") and f"reading:{name}" not in units and f"page:{name}" not in units):
            continue
        also = [f"drills:{name}"] if k != "drills" and f"drills:{name}" in units else []
        files = [f for u in [unit, *also] for f in tree.parts(u)]
        if unit in chapters:
            files += [f for n in ("mathematics.yaml", "notes.md") if (f := f"library/inquiries/{name}/{n}") in tree.files]
        files += [f for f in (f"{astra.KINDS[k]}/certificates/{name}.json",) if f in tree.files]
        said = {f: tree.read(f) for f in dict.fromkeys(files) if not f.endswith(".svg")}
        counts = {f: certificates(f, t) for f, t in said.items() if f.endswith(".yaml") or "/certificates/" in f}
        drill = [f for f in counts if "/drills/" in f or "/checks/" in f]
        used = {w for t in said.values() for w in re.findall(r"[a-z][\w-]*(?:\.[\w-]+)+", t)} & ids
        trust = [" ".join(t[max(0, m.start() - 80):m.end() + 160].split())[:260] for f, t in said.items() if f.endswith((".md", ".tsx", ".yaml")) for m in TRUST.finditer(t)
                 if not (f.endswith("notes.md") and re.match(r"\s*(?:Nothing|None)\b", t[m.end():]))]  # the heading of an empty list
        main = next(f for f in tree.parts(unit) if "/pictures/" not in f and (unit not in chapters or f.endswith("/text.md")))
        at = inquiry.get(name) if k == "reading" else name if k == "inquiry" else None
        rows[unit] = {
            "subject": subject.get(at, "Not in the plan") if k in ("reading", "inquiry") else field(name) if k in ("page", "drills") and "." in name
            else {"story": "Page of the day", "guide": "How to study"}.get(k, "Treatises and above"),
            "title": titles.get(name) or called(said[main], name) if k == "inquiry" else called(body[name], name) if name in body else called(said[main], name),
            "path": {"reading": f"/read/{name}", "page": f"/atom/{name}", "drills": None, "family": None,
                     "story": f"/day/{FIRST_DAY + datetime.timedelta(plan.index(name.lower()))}" if name.lower() in plan else None}.get(k, f"/{k}/{name}"),
            "marks": {u: tree.fingerprint(u) for u in [unit, *also]},
            "open": sum(bad for f, (_, bad) in counts.items() if f not in drill), "drills": sum(counts[f][1] for f in drill),
            "nolist": unit in chapters and f"library/inquiries/{name}/mathematics.yaml" not in tree.files or k not in ("inquiry", "drills", "family") and not any(f.endswith("mathematics.yaml") or "/certificates/" in f for f in files),
            "bare": sorted(used - sure), "trust": trust, "papers": sorted({p for t in said.values() for p in PAPER.findall(t)}),
            "asks": sum(asks[u] for u in [unit, *also]),
        }
    claims = collections.Counter(family[n] for n in body if kind[n] in CLAIMS)
    return {"sha": tree.sha, "rows": rows, "entries": entries, "narrow": narrow, "opens": opens, "claims": claims,
            "subjects": {f: field(n) for n, f in family.items()}, "atoms": {f"atom:{n}": tree.fingerprint(f"atom:{n}") for n in body}}


def when(url):
    """The number of a comment on GitHub. A later comment has a higher one."""
    found = re.search(r"issuecomment-(\d+)", url or "")
    return int(found[1]) if found else 0


def reads(read):
    """{(text, wording): the review in the ledger that read it}. A wording that kept the mathematics of an earlier one has
    the review of that one: the comment that says so is no review."""
    done = {}
    for r in read:  # in the order of the ledger: what is the same as something stands after it
        done[r["unit"], r["text"]] = done.get((r["unit"], r["was"])) if "was" in r else r["url"]
    return done


def judge(rows, sha, seen, done, ever, latest):
    """Where Astra's review of each text stands. settled: this wording. known: Astra found faults in this very wording. talk:
    there are corrections that Astra has not seen. older: an earlier wording was read. never: no record. A text may have been
    reviewed on a pull request of its own (`seen`) and in the ledger (`done`, `latest`): of one wording, the last word counts."""
    def one(unit, mark, whole):
        claim, fresh = latest.get(unit), (unit, mark) in done
        own = seen.get(whole)
        if own and fresh and when(done[unit, mark]) > when(own["url"]):
            own = None
        if own and claim and fresh and claim.get("turn") != astra_work.CLOSED and claim["state"] == "done" and when(claim.get("said")) > when(own["url"]):
            own = None
        if own:
            same = own["marks"].get(unit) == mark
            if not own["settled"]:  # the correction may be in the tools on the page
                return ("known" if same and not (own["tools"] and astra.git("diff", "--no-renames", "--name-only", own["sha"], sha, "--", *own["tools"]).strip()) else "talk"), own["url"]
            return ("settled" if same or (unit, mark) in done else "older"), own["url"]
        if claim and claim.get("turn") != astra_work.CLOSED and (claim["state"] == "done" or fresh):
            return "known" if fresh else "talk", claim.get("said") or claim["url"]
        if fresh:
            return "settled", ever.get(unit)
        if unit in ever or claim and claim["state"] == "done":
            return "older", ever.get(unit) or claim.get("said")
        return "never", None
    order = ("known", "never", "talk", "older", "settled")  # a known fault is never hidden behind another gap
    for unit, row in rows.items():
        states = [one(u, mark, unit) for u, mark in row["marks"].items()]
        worst = min(states, key=lambda s: order.index(s[0]))
        if {"talk", "known"} <= {s[0] for s in states}:
            worst = "talk", worst[1]  # one of the two, the text or its exercises, was corrected
        row["astra"], row["said"] = worst


def known(out, ref):
    """The facts of a commit, from the file that keeps them, or None."""
    try:
        found = json.loads((out.parent / f"verify-{ref[:12]}.json").read_text())
        return found if found["form"] == FORM else None
    except (OSError, ValueError, KeyError):
        return None


def main(out, online="origin/online", then=astra.AHEAD):
    os.chdir(astra.ROOT)
    out = Path(out).resolve()
    shas = [astra.git("rev-parse", "--verify", f"{ref}^{{commit}}").strip() for ref in (online, then)]
    have = {sha: known(out, sha) for sha in shas}
    new = [sha for sha, found in have.items() if not found]
    if new:
        with ProcessPoolExecutor(2, mp_context=multiprocessing.get_context("fork")) as pool:
            for sha, found in zip(new, pool.map(facts, new)):
                (out.parent / f"verify-{sha[:12]}.json").write_text(json.dumps({**found, "form": FORM}))
                have[sha] = known(out, sha)
    for old in out.parent.glob("verify-*.json"):
        if re.fullmatch(r"verify-[0-9a-f]{12}\.json", old.name) and old.name[7:19] not in {s[:12] for s in shas}:
            old.unlink()
    now, later = (have[sha] for sha in shas)

    read, _, _ = astra.ledger()
    done, ever = reads(read), {r["unit"]: r["url"] for r in read}
    latest = {u: c for c in astra_work.board() if c["kind"] == "review" for u in c["units"]}
    seen = single.reviews(out.parent / "single.json")
    judge(now["rows"], now["sha"], seen, done, ever, latest)
    if later is not now:
        judge(later["rows"], later["sha"], seen, done, ever, latest)
    texts = []
    for unit, row in now["rows"].items():
        after, marks = later["rows"].get(unit), row.pop("marks")
        texts.append({"id": unit, **row})
        if after and after.get("marks", marks) != marks or after and after is not row and any(after[k] != row[k] for k in ("astra", "open", "drills", "nolist", "bare", "trust", "papers")):
            texts[-1]["then"] = {k: after[k] for k in ("astra", "said", "open", "drills", "nolist", "bare", "trust", "papers")}
    still = {e["id"] for e in later["entries"]} | {a.removeprefix("atom:") for a in now["atoms"].keys() - later["atoms"].keys()}
    lacking = collections.Counter(e["family"] for e in now["entries"])
    soon = collections.Counter(e["family"] for e in now["entries"] if e["id"] not in still)
    ready = out.with_suffix(".new")
    ready.write_text(json.dumps({
        "at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="minutes"), "online": now["sha"], "next": later["sha"],
        "texts": texts,
        "families": [{"family": f, "subject": now["subjects"][f], "bare": n, "of": now["claims"][f], "soon": soon[f]} for f, n in lacking.most_common()],
        "entries": [{**e, **({} if e["id"] in still else {"soon": True})} for e in now["entries"]],
        "sentences": now["opens"], "narrow": now["narrow"], "claims": sum(now["claims"].values()),
        "read": sum((u, mark) in done for u, mark in now["atoms"].items()), "atoms": len(now["atoms"]),
    }, ensure_ascii=False))
    ready.replace(out)  # the desk never reads half a file
    print(len(texts), collections.Counter(t["astra"] for t in texts), "entries", len(now["entries"]), "of", sum(now["claims"].values()), "soon", sum(soon.values()))


if __name__ == "__main__":
    main(*sys.argv[1:])
