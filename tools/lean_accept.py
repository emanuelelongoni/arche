"""Check a list of Lean certificates before they are attached to atoms.

A list has one line for each certificate:

    atom id | lean/Arche/Lessons/<Folder>/<File>.lean | Full.Declaration.Name | scope

    python3 tools/lean_accept.py build/lean-lists/V10.txt              check
    python3 tools/lean_accept.py build/lean-lists/V10.txt --attach V10 check, attach, and import the files

The check builds the modules, refuses `sorry` and its relatives, and asks Lean which axioms each
declaration uses. It cannot see whether a theorem says what the atom says: read that yourself.
`--attach` writes the certificates into the atoms and the imports into lean/Arche/Lessons/Index/<ticket>.lean,
which lean/Arche/Lessons.lean already imports. So two tickets never change the same file.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_repeats import repeats  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by", "opaque")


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


def problems(certificates: list[list[str]], named: frozenset[str] = frozenset()) -> list[str]:
    bad = [f"{a} occurs {n} times" for a, n in Counter(r[0] for r in certificates).items() if n > 1]
    for atom, *_ in certificates:
        if not list((ROOT / "library/atoms").glob(f"*/{atom}.yaml")):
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
        check.write_text("".join(f"import {module(f)}\n" for f in files)
                         + "".join(f"#print axioms {r[2]}\n" for r in certificates), encoding="utf-8")
        r = lean("lake", "env", "lean", str(check))
    out = r.stdout + r.stderr
    used = {x.strip() for m in re.findall(r"depends on axioms: \[([^\]]*)\]", out, re.S) for x in m.split(",")}
    answers = len(re.findall(r"depends on axioms|does not depend on any axioms", out))
    if r.returncode or answers != len(certificates):
        return [f"{answers} of {len(certificates)} declarations found", out[-2000:]]
    return [f"axiom {a}" for a in sorted(used - ALLOWED - named)]


def attach(paths: list[Path], certificates: list[list[str]], ticket: str) -> None:
    index = LEAN / f"Arche/Lessons/Index/{ticket}.lean"
    if not index.exists():
        raise SystemExit(f"no index file for {ticket}: create {index.relative_to(ROOT)} and import it in Lessons.lean")
    for p in paths:
        subprocess.run([sys.executable, str(ROOT / "tools/atom_bundle.py"), "lean", str(p)], check=True)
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
    args = ap.parse_args()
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
        attach(args.lists, certificates, args.attach)
    return 0


if __name__ == "__main__":
    sys.exit(main())
