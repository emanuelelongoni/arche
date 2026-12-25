"""Collect the reading, its pictures, the library's problems and the drills into text.js and drills.js.

All of it belongs to the library and is only copied here. Run from the repository root:
    python3 docs/proposals/mastery/prototype/build.py [git-ref]
With a git ref the reading and its checks are taken from there.
"""
import json
import pathlib
import re
import subprocess
import sys
import tempfile

import yaml

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# The reading as it stood before the additions, which reading.js puts in; its source has them now.
REF = sys.argv[1] if len(sys.argv) > 1 else "43dc5a359"
READING = "library/developments/dev.grp.cosets.lagrange.equal-cosets"
PROBLEMS = ["x.grp.cosets.cosets.03", "x.grp.cosets.cosets.07", "x.grp.cosets.index.02",
            "x.grp.cosets.index.14", "x.grp.cosets.cosets.19"]
OWN = ("reading.js", "pages.js", "assignments.js")


def read(path):
    if REF:
        return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{REF}:{path}"], text=True)
    return (ROOT / path).read_text()


def atom(name):
    files = list((ROOT / "library/atoms").glob(f"*/{name}.yaml"))
    return yaml.safe_load(files[0].read_text()) if files else None


def proof_map(figures):
    """The site's own drawing of how the two proofs hang together."""
    spec = yaml.safe_load(read(f"{READING}/figures/two-proofs.yaml"))
    code = (ROOT / "web/lib/proofmap.ts").read_text().replace('import { inline } from "./render";', "const inline = (s: string) => s;")
    with tempfile.TemporaryDirectory() as tmp:
        t = pathlib.Path(tmp)
        (t / "map.ts").write_text(code)
        (t / "run.ts").write_text('import { proofMap } from "./map.ts";\nconst [spec, figs] = JSON.parse(process.argv[2]);\n'
                                  'process.stdout.write(JSON.stringify(proofMap(spec, (f) => figs[f] ?? null)));\n')
        return json.loads(subprocess.check_output(
            ["node", "--experimental-strip-types", "--no-warnings", str(t / "run.ts"), json.dumps([spec, figures])], text=True))


def js(name, var, value):
    text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    (HERE / name).write_text(f"// Written by build.py from the library. Do not edit.\nconst {var} = {text};\n")
    print(name, len(text) // 1024, "KB")


front, body = read(READING + ".md").split("---\n", 2)[1:]
checks = {}
for n in range(1, 10):
    c = yaml.safe_load(read(f"{READING}/checks/check-0{n}.yaml"))
    checks[f"check-0{n}"] = {k: c[k] for k in ("form", "question", "explanation", "table", "choice", "blanks", "order") if k in c}
problems = {p: {"title": atom(p)["title"], "q": atom(p)["body"], "sol": atom(p + ".solution")["body"]} for p in PROBLEMS}

# The drills. Marks go along, so that an answer is kept with them; the page never shows them.
drills = {"items": {}, "piles": {}, "families": {}}
for path in sorted((ROOT / "library/drills").glob("*.yaml")):
    d = yaml.safe_load(path.read_text())
    for pile in d.get("piles", []):
        entries = []
        for x in pile["items"]:
            if "id" in x:
                drills["items"][x["id"]] = {k: v for k, v in x.items() if k not in ("id", "lean")} | (
                    {"options": d["tools"]} if x["form"] == "tool" else {})
            entries.append({k: x[k] for k in ("id", "use", "check", "family") if k in x})
        drills["piles"][f'{path.stem}#{pile["name"]}'] = {k: pile[k] for k in ("title", "show", "note") if k in pile} | {"items": entries}
for path in sorted((ROOT / "library/drills/families").glob("*.yaml")):
    f = yaml.safe_load(path.read_text())
    keep = ("form", "many", "options", "rows", "question", "question_end", "world_notes", "explanation", "draw", "marks")
    rows = json.loads((ROOT / f"library/drills/banks/{path.stem}.json").read_text())
    drills["families"][path.stem] = {k: f[k] for k in keep if k in f and not (k == "options" and isinstance(f[k], str))} | {"cases": rows}
js("drills.js", "DRILLS", drills)

own = "".join((HERE / f).read_text() for f in OWN)
said = json.dumps([drills["items"], drills["piles"]], ensure_ascii=False)
figures = {p.stem: p.read_text() for p in sorted((ROOT / "library/drills/figures").glob("*.svg"))}
shown = subprocess.check_output(["git", "-C", str(ROOT), "ls-tree", "--name-only", REF or "HEAD", f"{READING}/figures/"], text=True)
figures |= {pathlib.Path(p).stem: read(p) for p in shown.split() if p.endswith(".svg")}
wanted = set(re.findall(r"!\[([\w-]+)\]", body + own + said)) | set(re.findall(r'\w+: "([a-z\d]+)"', own.split("NOTE_FIGURES", 1)[1].split(";")[0]))
print("no such figure:", sorted(wanted - set(figures)) or "none", "| not shown:", sorted(set(figures) - wanted) or "none")

text = body + json.dumps(problems) + own + said
titles = {}
for name in set(re.findall(r"\[\[([\w.\-]+)\]\]", text)) | set(re.findall(r'"((?:grp|tech|x|ring|fld|lin)\.[\w.\-]+)"', own)):
    a = atom(name)
    if a is None:
        print("no such atom:", name)
        continue
    titles[name] = a.get("title") or name.split(".")[-1].replace("-", " ")
js("text.js", "TEXT", {"title": yaml.safe_load(front)["title"], "body": body, "checks": checks, "problems": problems, "titles": titles,
                       "figures": {k: figures[k] for k in sorted(wanted & set(figures))}, "map": proof_map(figures)})
