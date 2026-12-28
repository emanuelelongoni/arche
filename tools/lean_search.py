#!/usr/bin/env python3
"""Find lemmas in Archē's own Lean files, Mathlib, TauCeti, Hex and Foundation, without the network.

    python3 tools/lean_search.py doubly stochastic permutation        # best matches, for each library
    python3 tools/lean_search.py --in Mathlib,Arche spectral theorem hermitian -n 15
    python3 tools/lean_search.py --scout lin.inequalities.trace.proof  # what might serve this proof

The search knows names (split into words), doc comments and statements. It ranks by words, so try
several wordings, and the way Mathlib would name the lemma. A hit is a suggestion: read the statement.

`--scout` starts from an atom. It lists the certificates of the atoms it uses, then hits for each step.

The index of the libraries is built at the first call, and again when their versions change. Archē's
files are read afresh each time.
"""
import argparse
import re
import sqlite3
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PACKAGES = LEAN / ".lake/packages"
INDEX = LEAN / ".lake/search.db"
FORMAT = "1"
SCHEMA = ("CREATE VIRTUAL TABLE {} USING fts5(words, doc, statement, name UNINDEXED, lib UNINDEXED, "
          "place UNINDEXED, tokenize='porter unicode61')")
DECLARATION = re.compile(
    r"^(?P<mods>(?:@\[[^\]]*\]\s*|private |protected |noncomputable |public |nonrec |scoped |partial |unsafe )*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(?P<name>[^\s:({\[⦃]+)(?P<rest>.*)")
SCOPE = re.compile(r"^(?:noncomputable |public )?(namespace|section|end)\b[ \t]*(\S*)")
STOP = set("""a an and any are as at be by can does each every for from has have holds if in into is it its let of on one
only or other part so some such than that the their them then there these they this to two we which with all also
write first second third step proof show shows use uses used take takes gives give where when same follows claim
statement answer argument idea number numbers case cases""".split())


def words(name: str) -> str:
    """Split Foo.bar_bazQux into foo bar baz qux."""
    return re.sub(r"[._']+", " ", re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", name))


def declarations(path: Path, place: str, lib: str) -> list[tuple]:
    out, scopes, doc, lines = [], [], "", path.read_text(encoding="utf-8", errors="ignore").split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("/-"):
            block = [line]
            while "-/" not in block[-1] and i + 1 < len(lines):
                i += 1
                block.append(lines[i])
            text = " ".join(block)
            if line.startswith("/--"):
                doc = text[3:].split("-/")[0].strip()[:400]
        elif m := SCOPE.match(line):
            if m[1] != "end":
                scopes.append(m[2] if m[1] == "namespace" else None)
            elif scopes:
                scopes.pop()
        elif m := DECLARATION.match(line):
            if "private" not in m["mods"]:
                text = m["rest"]
                for more in lines[i + 1:i + 12]:
                    if ":=" in text or not more.startswith((" ", "\t")):
                        break
                    text += " " + more.strip()
                name = ".".join([s for s in scopes if s] + [m["name"]])
                name = m["name"][7:] if m["name"].startswith("_root_.") else name
                statement = f"{m['kind']} {name}{text.split(':= ')[0].removesuffix(':=')}"
                out.append((words(name), doc, re.sub(r"\s+", " ", statement)[:420], name, lib, f"{place}:{i + 1}"))
            doc = ""
        elif line and not line.startswith((" ", "@", "--", "set_option", "open ", "omit ", "include ")):
            doc = ""
        i += 1
    return out


def job(item):
    return declarations(*item)


def libraries() -> list[tuple[str, Path, Path]]:
    """Library, folder of the sources, and the folder that module names start from."""
    found = [("Mathlib", PACKAGES / "mathlib/Mathlib", PACKAGES / "mathlib"),
             ("TauCeti", PACKAGES / "TauCeti/TauCeti", PACKAGES / "TauCeti"),
             ("Foundation", PACKAGES / "Foundation/Foundation", PACKAGES / "Foundation")]
    found += [("Hex", p, p) for p in sorted(PACKAGES.glob("Hex*")) if p.is_dir()]
    return [x for x in found if x[1].exists()]


def index() -> sqlite3.Connection:
    stamp = FORMAT + (LEAN / "lake-manifest.json").read_text() + " ".join(x[0] for x in libraries())
    if INDEX.exists():
        db = sqlite3.connect(f"file:{INDEX}?mode=ro", uri=True)
        try:
            if db.execute("SELECT text FROM stamp").fetchone()[0] == stamp:
                return db
        except sqlite3.Error:
            pass
        db.close()
    if not libraries():
        sys.exit("no libraries under lean/.lake/packages: prepare Lean first")
    print("building the index of the libraries once; this takes about a minute", file=sys.stderr)
    files = [(p, str(p.relative_to(base).with_suffix("")).replace("/", "."), lib)
             for lib, folder, base in libraries() for p in sorted(folder.rglob("*.lean")) if ".lake" not in p.relative_to(base).parts]
    import os
    INDEX.parent.mkdir(parents=True, exist_ok=True)
    draft = INDEX.with_suffix(f".{os.getpid()}")
    db = sqlite3.connect(draft)
    db.execute("PRAGMA journal_mode=OFF")
    db.execute("PRAGMA synchronous=OFF")
    db.execute(SCHEMA.format("decl"))
    with ProcessPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        for rows in pool.map(job, files, chunksize=200):
            db.executemany("INSERT INTO decl VALUES (?,?,?,?,?,?)", rows)
    db.execute("CREATE TABLE stamp (text)")
    db.execute("INSERT INTO stamp VALUES (?)", (stamp,))
    db.commit()
    db.close()
    draft.replace(INDEX)
    return sqlite3.connect(f"file:{INDEX}?mode=ro", uri=True)


def own() -> sqlite3.Connection:
    db = sqlite3.connect(":memory:")
    db.execute(SCHEMA.format("decl"))
    for p in sorted((LEAN / "Arche").rglob("*.lean")):
        module = str(p.relative_to(LEAN).with_suffix("")).replace("/", ".")
        db.executemany("INSERT INTO decl VALUES (?,?,?,?,?,?)", declarations(p, module, "Arche"))
    return db


def terms(text: str) -> list[str]:
    text = re.sub(r"\$[^$]*\$", " ", text)
    text = re.sub(r"\[\[[^\]]*\]\]", " ", text)
    seen = [w.lower() for w in re.findall(r"[^\W\d_]{2,}", words(text))]
    return list(dict.fromkeys(w for w in seen if w not in STOP))


def hits(db: sqlite3.Connection, lib: str, query: list[str], n: int) -> list[tuple]:
    """Rows with all the words first, then rows with some of them."""
    rows, seen = [], set()
    for link in (" AND ", " OR "):
        match = link.join(f'"{w}"' for w in query)
        if not match or len(rows) >= n:
            break
        for row in db.execute("SELECT name, statement, doc, place FROM decl WHERE decl MATCH ? AND lib = ? "
                              "ORDER BY bm25(decl, 6.0, 3.0, 1.0) LIMIT ?", (match, lib, n)):
            if row[0] not in seen and len(rows) < n:
                seen.add(row[0])
                rows.append(row)
    return rows


def show(rows: list[tuple], lib: str) -> None:
    for name, statement, doc, place in rows:
        print(f"  [{lib}] {statement[:260]}\n      {place}" + (f"  -- {doc[:150]}" if doc else ""))


def close(row: tuple, query: list[str]) -> bool:
    """At least half of the words of the query, and at least two of them, occur in the row."""
    text = f"{words(row[0])} {row[1]} {row[2]}".lower()
    found = sum(w[:6].rstrip("es") in text for w in query)
    return found >= max(min(2, len(query)), (len(query) + 1) // 2)


def scout(ids: list[str], bases: dict, n: int) -> None:
    import yaml
    atoms = {p.stem: p for p in (ROOT / "library/atoms").glob("*/*.yaml")}
    records: dict[str, dict] = {}

    def load(key):
        if key not in records:
            records[key] = yaml.safe_load(atoms[key].read_text(encoding="utf-8")) if key in atoms else {}
        return records[key]

    proofs: dict[str, list[str]] = {}
    for key in atoms:
        if ".proof" in key:
            proofs.setdefault(key.split(".proof")[0], []).append(key)
    shown: set[str] = set()
    for key in ids:
        atom = load(key)
        if not atom:
            sys.exit(f"no atom {key}")
        print(f"\n# {key}: {atom.get('title', '')}")
        used = [r["atom"] for r in atom.get("requires") or []] + re.findall(r"\[\[([\w.-]+)(?:\|[^\]]+)?\]\]", atom.get("body", ""))
        target = atom.get("proves")
        for need in dict.fromkeys(used):
            for holder in [need, *proofs.get(need, [])]:
                for block in as_list(load(holder).get("lean")):
                    print(f"  certified, may be imported: {holder} = {block.get('declaration') or block}")
        for step in [{"title": atom.get("title", ""), "output": (load(target).get("title", "") if target else "")},
                     *(atom.get("steps") or [])]:
            text = f"{step.get('title', '')} {step.get('output', '')}"
            query = terms(text)[:9]
            if query:
                print(f"## {step.get('id', 'title')}: {step.get('title', '')}")
                for lib, db in bases.items():
                    good = [h for h in hits(db, lib, query, 5 * n) if h[0] not in shown and close(h, query)]
                    for name, _, doc, place in good[:n]:
                        shown.add(name)
                        print(f"  [{lib}] {name} ({place.split(':')[0]})" + (f"  -- {doc[:110]}" if doc else ""))


def as_list(value) -> list[dict]:
    value = value if isinstance(value, list) else [value] if value else []
    return [x if isinstance(x, dict) else {"declaration": str(x)} for x in value]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("words", nargs="+", help="words to look for, or atom IDs with --scout")
    ap.add_argument("--scout", action="store_true", help="take the words from atoms")
    ap.add_argument("--in", dest="libs", default="Arche,Mathlib,TauCeti,Hex,Foundation", help="libraries, separated by commas")
    ap.add_argument("-n", type=int, help="hits for each library (default 6, with --scout 3)")
    args = ap.parse_args()
    held = {x[0] for x in libraries()}
    libs = [x for x in args.libs.split(",") if x == "Arche" or x in held]
    rest = index() if set(libs) - {"Arche"} else None
    bases = {x: own() if x == "Arche" else rest for x in libs}
    if args.scout:
        scout(args.words, bases, args.n or 3)
        return
    for lib, db in bases.items():
        show(hits(db, lib, terms(" ".join(args.words)), args.n or 6), lib)


if __name__ == "__main__":
    main()
