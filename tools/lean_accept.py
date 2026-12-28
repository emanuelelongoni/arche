"""Check a list of Lean certificates before they are attached to atoms.

A list has one line for each certificate:

    atom id | lean/Arche/Lessons/<Folder>/<File>.lean | Full.Declaration.Name | scope

For a claim of a page or a drill the first field is `<YAML file>#<id>`, and
for one that stands in no file of ours `asked#<name>`.

    python3 tools/lean_accept.py build/lean-lists/V10.txt              check
    python3 tools/lean_accept.py build/lean-lists/V10.txt --attach V10 check, attach, and import the files

The check builds the modules, refuses `sorry` and its relatives, and asks Lean which axioms each
declaration uses. A certificate that leans on an outside library is exported and checked again from nothing by every
kernel that comes with Lean (tools/lean_outside.py). It cannot see whether a theorem says what the atom
says: read that yourself, and the definitions of a library that it lists.
`--attach` writes the certificates into the atoms and the imports into lean/Arche/Lessons/Index/<ticket>.lean,
which lean/Arche/Lessons.lean already imports. So two tickets never change the same file.
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_outside  # noqa: E402
from lean_repeats import repeats  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by", "opaque",
             "skipKernelTC", "addDecl")


def rows(paths: list[Path]) -> list[list[str]]:
    out = []
    for p in paths:
        for line in filter(str.strip, p.read_text(encoding="utf-8").splitlines()):
            row = [x.strip() for x in line.split("|", 3)]
            if len(row) != 4 or not all(row):
                raise SystemExit(f"{p.name}: not four fields: {line[:80]}")
            out.append(row)
    return out


def module(path: str) -> str:
    return path[len("lean/"):-len(".lean")].replace("/", ".")


def forbidden_words(text: str) -> list[str]:
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    return [w for w in FORBIDDEN if re.search(r"(?<![\w.])" + w + r"\b", text)]


def lean(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(args, cwd=LEAN, capture_output=True, text=True)


def in_parts(ask, items: list) -> list:
    """The answers of `ask` to all items. One process may map only so many files, so halve what is too much."""
    answer = ask(items)
    if len(items) > 1 and "memory mapping limit" in answer.stdout + (answer.stderr or ""):
        middle = len(items) // 2
        return in_parts(ask, items[:middle]) + in_parts(ask, items[middle:])
    return [answer]


def problems(certificates: list[list[str]], named: frozenset[str] = frozenset()) -> list[str]:
    bad = [f"{a} occurs {n} times" for a, n in Counter(r[0] for r in certificates).items() if n > 1]
    for atom, *_ in certificates:
        if "#" in atom:  # an entry of a file of claims or drills
            if not atom.startswith("asked#") and not (ROOT / atom.split("#")[0]).is_file():
                bad.append(f"no file {atom.split('#')[0]}")
        elif not list((ROOT / "library/atoms").glob(f"*/{atom}.yaml")):
            bad.append(f"no atom {atom}")
    files = sorted({r[1] for r in certificates})
    for f in files:
        if not (ROOT / f).exists():
            bad.append(f"no file {f}")
            continue
        text = (ROOT / f).read_text(encoding="utf-8")
        bad += [f"{f}: {w}" for w in forbidden_words(text)]
        if module(f) not in re.findall(r"^namespace (\S+)", text, re.M):
            bad.append(f"{f}: the namespace must be {module(f)}")
    if bad:
        return bad
    r = lean("lake", "build", *map(module, files))
    if r.returncode:
        return ["the build fails", (r.stdout + r.stderr)[-3000:]]
    # a file of its own for each run, so that two runs at once do not read each other's answers
    with tempfile.TemporaryDirectory() as folder:
        check = Path(folder) / "axioms.lean"

        def ask(some: list[str]) -> subprocess.CompletedProcess:
            check.write_text("".join(f"import {module(f)}\n" for f in some)
                             + "".join(f"#print axioms {r[2]}\n" for r in certificates if r[1] in some),
                             encoding="utf-8")
            return lean("lake", "env", "lean", str(check))

        parts = in_parts(ask, files)
    out = "".join(r.stdout + r.stderr for r in parts)
    used = {x.strip() for m in re.findall(r"depends on axioms: \[([^\]]*)\]", out, re.S) for x in m.split(",")}
    answers = len(re.findall(r"depends on axioms|does not depend on any axioms", out))
    if any(r.returncode for r in parts) or answers != len(certificates):
        return [f"{answers} of {len(certificates)} declarations found", out[-2000:]]
    bad = [f"axiom {a}" for a in sorted(used - ALLOWED - named)]
    if not bad and not named:  # a named axiom is the subject of its atom, and the check would refuse it
        bad, notes = lean_outside.problems(LEAN, [(module(r[1]), r[2]) for r in certificates])
        print(*notes, sep="\n", end="\n" if notes else "")
    return bad


def enter(text: str, claim: str, path: str, declaration: str, scope: str) -> str:
    """The YAML of a page's claims or of drills, with the certificate of one entry filled in; other lines stay."""
    lines = text.splitlines()
    start = next((i for i, x in enumerate(lines) if re.fullmatch(rf" *- id: *['\"]?{re.escape(claim)}['\"]?", x)), None)
    begin = next((i for i in range(start + 1, len(lines)) if re.fullmatch(r" *lean:( *\{.*)?", lines[i])), None) if start is not None else None
    if begin is None or any(re.match(r" *- id:", x) for x in lines[start + 1:begin]):
        raise SystemExit(f"no open certificate for {claim}")
    pad = lines[begin][:lines[begin].index("lean:")]
    end = begin + 1
    while end < len(lines) and (not lines[end].strip() or lines[end].startswith(pad + " ")):
        end += 1
    block = ["status: certified", f"path: {path}", f"declaration: {declaration}", f"scope: {json.dumps(scope, ensure_ascii=False)}"]
    return "\n".join(lines[:begin] + [f"{pad}lean:"] + [f"{pad}  {x}" for x in block] + lines[end:]) + "\n"


def attach(certificates: list[list[str]], ticket: str) -> None:
    index = LEAN / f"Arche/Lessons/Index/{ticket}.lean"
    if not index.exists():
        raise SystemExit(f"no index file for {ticket}: create {index.relative_to(ROOT)} and import it in Lessons.lean")
    for where, path, declaration, scope in (r for r in certificates if "#" in r[0]):
        name, claim = where.split("#", 1)
        if name == "asked":
            print(f"enter by hand: {where}, {path}, {declaration}")
            continue
        file = ROOT / name
        file.write_text(enter(file.read_text(encoding="utf-8"), claim, path, declaration, scope), encoding="utf-8")
    atoms = [r for r in certificates if "#" not in r[0]]
    if atoms:
        with tempfile.TemporaryDirectory() as folder:
            some = Path(folder) / "atoms.txt"
            some.write_text("".join(" | ".join(r) + "\n" for r in atoms), encoding="utf-8")
            subprocess.run([sys.executable, str(ROOT / "tools/atom_bundle.py"), "lean", str(some)], check=True)
    text = index.read_text(encoding="utf-8")
    old = set(re.findall(r"^import (\S+)", text, re.M))
    rest = "\n".join(x for x in text.splitlines() if not x.startswith("import ")).strip()
    new = sorted(old | {module(r[1]) for r in certificates})
    index.write_text("".join(f"import {m}\n" for m in new) + f"\n{rest}\n", encoding="utf-8")
    print(f"{len(new)} files imported in {index.relative_to(ROOT)}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lists", type=Path, nargs="+")
    ap.add_argument("--attach", metavar="TICKET")
    ap.add_argument("--axiom", action="append", default=[], metavar="NAME",
                    help="a foundational axiom that the atom itself names; see docs/agents/lean-libraries.md")
    ap.add_argument("--tree", type=Path, help="check the files of this checkout instead of the one that holds the tool")
    args = ap.parse_args()
    if args.tree:
        global ROOT, LEAN
        ROOT, LEAN = args.tree.resolve(), args.tree.resolve() / "lean"
    certificates = rows(args.lists)
    if not certificates:
        raise SystemExit("the lists are empty")
    bad = problems(certificates, frozenset(args.axiom))
    files = {str(ROOT / r[1]) for r in certificates}
    copies = [g for g in repeats(sorted((LEAN / "Arche").rglob("*.lean"))) if files & {p for p, _ in g[1]}]
    if copies:
        print(f"NOTE: {len(copies)} proofs in these files stand elsewhere word for word. Share them: tools/lean_repeats.py <file>")
    if bad:
        print("REJECTED", *bad, sep="\n")
        return 1
    shared = [d for d, n in Counter(r[2] for r in certificates).items() if n > 1]
    if shared:
        print("one declaration for several atoms, look at them:", *shared)
    print(f"ACCEPTED {len(certificates)} certificates in {len({r[1] for r in certificates})} files")
    if args.attach:
        attach(certificates, args.attach)
    return 0


if __name__ == "__main__":
    sys.exit(main())
