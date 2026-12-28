#!/usr/bin/env python3
"""Write atoms from a compact text bundle, and attach Lean certificates to them.

  python3 tools/atom_bundle.py write <bundle.txt> --cluster lin-systems --source <repo path> [--force]
  python3 tools/atom_bundle.py lean <list.txt>        # lines: atom | path | declaration | scope
  python3 tools/atom_bundle.py inventory <cluster>... # recount library/clusters/<cluster>.json

A bundle is a sequence of atoms. Each starts with a line "@@ <id> <kind>", then fields one per
line, an empty line, and the body. The parts of a field are separated by " ; ".

  title: Uniform fibres
  gist: One sentence.
  need: <atom> ; <capability> ; <reason>
  step: <title> ; <after, e.g. s1 s2>          one line per "*Step n.*" of the body, in order
  hyp: <hypothesis> ; <steps that use it, or -> ; <note, needed with ->
  tech: <technique atom> ; <s1 | s1 s3 | whole> ; <citation>
  rel: <relation> ; <target> ; <reason>
  exercise: <atom> ; <capability>      cue: named|hinted|unnamed      difficulty: idea, length
  compares: <proof> <proof> ...
  proves: / refutes: / solves:         inferred from the ID when left out

The output of a step is the first sentence after its number, with the formula displayed in it. Parts are the lines of the body that
hold a title alone in italics. A cluster that does not exist needs --scope "<one sentence>".
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
ATOMS = ROOT / "library" / "atoms"
CLUSTERS = ROOT / "library" / "clusters"
ORDER = ["id", "kind", "cluster", "status", "title", "gist", "body", "source", "references", "proves",
         "refutes", "solves", "compares", "requires", "relations", "parts", "steps", "hypotheses",
         "techniques", "exercises", "cue", "difficulty", "lean"]
STEP = re.compile(r"^\*Step (\d+)\.\*\s+(.*)$", re.M)
PART = re.compile(r"^\*([^*\n]+)\*$", re.M)


class Dumper(yaml.SafeDumper):
    pass


Dumper.add_representer(str, lambda d, s: d.represent_scalar(
    "tag:yaml.org,2002:str", s, style="|" if "\n" in s else None))


def first_sentence(text: str) -> str:
    """The text up to the first full stop outside mathematics that ends a sentence."""
    in_math = False
    for i, c in enumerate(text):
        if c == "$":
            in_math = not in_math
        elif c == "." and not in_math and (i + 1 == len(text) or text[i + 1] == " "):
            return text[:i + 1]
    return text


def output_of(body: str, step: re.Match) -> str:
    """The first sentence of a step, with the displayed formula if the sentence runs into one."""
    sentence = first_sentence(step.group(2))
    if sentence.endswith((".", "?")):
        return sentence
    display = re.match(r"\s*\$\$(.+?)\$\$", body[step.end():], re.S)
    if not display:
        return sentence
    formula = " ".join(display.group(1).split()).removesuffix(r"\qquad").strip().rstrip(".,;")
    return f"{sentence} ${formula}$."


def slug(title: str) -> str:
    known = {"The idea": "idea", "The argument": "argument", "Remarks": "remarks", "The answer": "answer"}
    return known.get(title) or re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


def split(value: str, n: int, where: str) -> list[str]:
    parts = [p.strip() for p in value.split(" ; ")]
    if len(parts) != n:
        raise SystemExit(f"{where}: expected {n} parts separated by ' ; ', found {len(parts)}: {value}")
    return parts


def parse(chunk: str, cluster: str, source: str) -> dict:
    head, _, rest = chunk.partition("\n")
    ident, kind = head.split()
    fields, _, body = rest.partition("\n\n")
    atom = {"id": ident, "kind": kind, "cluster": cluster, "status": "draft",
            "body": body.strip(), "source": {"path": source, "original": True}, "references": []}
    titles = []
    for line in filter(str.strip, fields.splitlines()):
        key, _, value = line.partition(":")
        value = value.strip()
        if key in ("title", "gist", "proves", "refutes", "solves", "cue"):
            atom[key] = value
        elif key == "need":
            a, c, r = split(value, 3, ident)
            atom.setdefault("requires", []).append({"atom": a, "capability": c, "reason": r})
        elif key == "rel":
            k, t, r = split(value, 3, ident)
            atom.setdefault("relations", []).append({"relation": k, "target": t, "reason": r})
        elif key == "tech":
            t, s, c = split(value, 3, ident)
            atom.setdefault("techniques", []).append(
                {"atom": t, "citation": c, "span": "whole" if s == "whole" else s.split()})
        elif key == "hyp":
            h, used, *note = [p.strip() for p in value.split(" ; ")]
            entry = {"hypothesis": h, "used_in": [] if used == "-" else used.split()}
            if note:
                entry["note"] = note[0]
            atom.setdefault("hypotheses", []).append(entry)
        elif key == "step":
            title, _, after = value.partition(" ; ")
            titles.append((title.strip(), after.split()))
        elif key == "exercise":
            a, c = split(value, 2, ident)
            atom.setdefault("exercises", []).append({"atom": a, "capability": c})
        elif key == "difficulty":
            atom[key] = [d.strip() for d in value.split(",")]
        elif key == "compares":
            atom[key] = value.split()
        else:
            raise SystemExit(f"{ident}: unknown field {key!r}")
    if kind == "proof" and "proves" not in atom:
        atom["proves"] = re.sub(r"\.proof(-[a-z0-9-]+)?$", "", ident)
    if kind == "witness" and "refutes" not in atom:
        atom["refutes"] = ident.removesuffix(".witness")
    if kind == "solution" and "solves" not in atom:
        atom["solves"] = ident.removesuffix(".solution")
    parts = [{"id": slug(t), "title": t} for t in PART.findall(atom["body"])]
    if parts:
        atom["parts"] = parts
    found = list(STEP.finditer(atom["body"]))
    if [int(m.group(1)) for m in found] != list(range(1, len(found) + 1)):
        raise SystemExit(f"{ident}: steps are not numbered 1, 2, 3, …")
    if titles and len(titles) != len(found):
        raise SystemExit(f"{ident}: {len(titles)} step lines for {len(found)} steps in the body")
    if found:
        atom["steps"] = []
        for i, m in enumerate(found):
            step = {"id": f"s{m.group(1)}", "output": output_of(atom["body"], m)}
            if titles:
                step["title"] = titles[i][0]
                if titles[i][1]:
                    step["after"] = titles[i][1]
            atom["steps"].append(step)
    return {k: atom[k] for k in ORDER if k in atom}


def path_of(atom: str) -> Path:
    hits = list(ATOMS.glob(f"*/{atom}.yaml"))
    if len(hits) != 1:
        raise SystemExit(f"{atom}: {len(hits)} files")
    return hits[0]


def dump(path: Path, atom: dict) -> None:
    path.write_text(yaml.dump(atom, Dumper=Dumper, sort_keys=False, allow_unicode=True, width=110),
                    encoding="utf-8")


def recount(cluster: str, scope: str | None = None, prefix: str | None = None) -> None:
    path = CLUSTERS / f"{cluster}.json"
    if path.exists():
        data = json.loads(path.read_text(encoding="utf-8"))
    elif scope and prefix:
        data = {"id": prefix, "scope": scope, "anchors": []}
    else:
        raise SystemExit(f"cluster {cluster} is new: give --scope")
    kinds = Counter()
    for f in sorted((ATOMS / cluster).glob("*.yaml")):
        kinds[re.search(r"^kind: (\S+)", f.read_text(encoding="utf-8"), re.M)[1]] += 1
    data["inventory"] = dict(sorted(kinds.items()))
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def check(bundle: Path) -> int:
    """Print what would go wrong with a bundle: unreadable atoms, unknown and repeated IDs, stock reasons."""
    text, bad = bundle.read_text(encoding="utf-8"), []
    for c in re.split(r"^@@ ", text, flags=re.M)[1:]:
        try:
            parse(c, "x-y", "docs/x.md")
        except (SystemExit, Exception) as e:
            bad.append(f"{c.split()[0]}: {type(e).__name__} {e}")
    own = re.findall(r"^@@ (\S+)", text, re.M)
    bad += [f"title ends with a full stop: {x}" for x in re.findall(r"^title: (.*\.)$", text, re.M)]
    cited = (set(re.findall(r"^need: (\S+)", text, re.M)) | set(re.findall(r"^rel: \S+ ; (\S+)", text, re.M))
             | set(re.findall(r"\[\[([^\]|]+)(?:\|[^\]]+)?\]\]", text)))
    held = {p.stem for p in ATOMS.glob("*/*.yaml")}
    bad += [f"unknown ID {i}" for i in sorted(cited - held - set(own))]
    bad += [f"repeated ID {i}" for i in sorted({i for i in own if own.count(i) > 1})]
    reasons = re.findall(r"^need: \S+ ; \S+ ; (.*)", text, re.M)
    bad += [f"the same reason more than three times: {r}" for r in sorted({r for r in reasons if reasons.count(r) > 3})]
    print(*bad, f"{len(own)} atoms, {len(bad)} problems", sep="\n")
    return 1 if bad else 0


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    w = sub.add_parser("write")
    w.add_argument("bundle", type=Path)
    w.add_argument("--cluster", required=True)
    w.add_argument("--source", required=True)
    w.add_argument("--scope")
    w.add_argument("--force", action="store_true")
    sub.add_parser("lean").add_argument("list", type=Path)
    sub.add_parser("inventory").add_argument("clusters", nargs="+")
    sub.add_parser("check").add_argument("bundle", type=Path)
    args = ap.parse_args()
    if args.command == "inventory":
        for c in args.clusters:
            recount(c)
        return
    if args.command == "check":
        raise SystemExit(check(args.bundle))
    if args.command == "lean":
        n = 0
        for line in filter(str.strip, args.list.read_text(encoding="utf-8").splitlines()):
            ident, path, declaration, scope = [p.strip() for p in line.split("|", 3)]
            if not (ROOT / path).exists():
                raise SystemExit(f"{ident}: no file {path}")
            f = path_of(ident)
            atom = yaml.safe_load(f.read_text(encoding="utf-8"))
            atom["lean"] = {"path": path, "declaration": declaration, "scope": scope}
            dump(f, atom)
            n += 1
        print(f"{n} certificates attached")
        return
    text = args.bundle.read_text(encoding="utf-8")
    atoms = [parse(c, args.cluster, args.source) for c in re.split(r"^@@ ", text, flags=re.M)[1:]]
    folder = ATOMS / args.cluster
    folder.mkdir(parents=True, exist_ok=True)
    kept = 0
    for atom in atoms:
        elsewhere = [p for p in ATOMS.glob(f"*/{atom['id']}.yaml") if p.parent != folder]
        if elsewhere:
            raise SystemExit(f"{atom['id']} exists in {elsewhere[0].parent.name}")
        path = folder / f"{atom['id']}.yaml"
        if path.exists():
            if not args.force:
                kept += 1
                continue
            old = yaml.safe_load(path.read_text(encoding="utf-8"))
            if "lean" in old:
                atom["lean"] = old["lean"]
        dump(path, atom)
    prefix = ".".join(next(a["id"] for a in atoms if not a["id"].startswith("x.")).split(".")[:2])
    recount(args.cluster, args.scope, prefix)
    print(f"{len(atoms) - kept} written, {kept} kept")


if __name__ == "__main__":
    sys.exit(main())
