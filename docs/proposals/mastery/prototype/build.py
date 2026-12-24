"""Collect the reading, its checks and the library's problems into text.js.

The reading belongs to library/developments and is only copied here. Run from the repository root:
    python3 docs/proposals/mastery/prototype/build.py [git-ref]
With a git ref the reading and its checks are taken from there.
"""
import json
import pathlib
import re
import subprocess
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[4]
REF = sys.argv[1] if len(sys.argv) > 1 else None
READING = "library/developments/dev.grp.cosets.lagrange.equal-cosets"
PROBLEMS = ["x.grp.cosets.cosets.03", "x.grp.cosets.cosets.07", "x.grp.cosets.index.02",
            "x.grp.cosets.index.14", "x.grp.cosets.cosets.19"]


def read(path):
    if REF:
        return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{REF}:{path}"], text=True)
    return (ROOT / path).read_text()


def atom(name):
    files = list((ROOT / "library/atoms").glob(f"*/{name}.yaml"))
    return yaml.safe_load(files[0].read_text()) if files else None


front, body = read(READING + ".md").split("---\n", 2)[1:]
checks = {}
for n in range(1, 10):
    c = yaml.safe_load(read(f"{READING}/checks/check-0{n}.yaml"))
    checks[f"check-0{n}"] = {k: c[k] for k in ("form", "question", "explanation", "table", "choice", "blanks", "order") if k in c}
problems = {p: {"title": atom(p)["title"], "q": atom(p)["body"], "sol": atom(p + ".solution")["body"]} for p in PROBLEMS}

own = "".join((pathlib.Path(__file__).parent / f).read_text() for f in ("reading.js", "pages.js"))
text = body + json.dumps(problems) + own
titles = {}
for name in set(re.findall(r"\[\[([\w.\-]+)\]\]", text)) | set(re.findall(r'"((?:grp|tech|x|ring|fld|lin)\.[\w.\-]+)"', own)):
    a = atom(name)
    if a is None:
        print("no such atom:", name)
        continue
    titles[name] = a.get("title") or name.split(".")[-1].replace("-", " ")

out = {"title": yaml.safe_load(front)["title"], "body": body, "checks": checks, "problems": problems, "titles": titles}
(pathlib.Path(__file__).parent / "text.js").write_text(
    "// Written by build.py from the library. Do not edit.\nconst TEXT = " + json.dumps(out, ensure_ascii=False, indent=1) + ";\n")
print(len(titles), "titles,", len(checks), "checks")
