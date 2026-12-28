"""Check certificates that lean on an outside library: does the library prove what it seems to prove?

    python3 tools/lean_outside.py build/lean-lists/V10.txt                  the certificates of a list
    python3 tools/lean_outside.py --all                                     every certificate of the library
    python3 tools/lean_outside.py --tree <checkout> …                       of another checkout

Outside is every package but Mathlib and what Mathlib itself needs. Certificates that reach none are passed over.
For the others the tool

1. exports each theorem with all that it rests on, Mathlib included, from the compiled files;
2. has the export checked from nothing by all kernels that come with Lean (`lake check --paranoid`), which also
   refuses any axiom but the three standard ones. So it does not matter by what means the library got its
   theorems past the compiler;
3. lists the definitions of the library that the statement itself uses. No program can tell whether a
   definition means what its name says: read each one, and say so in the scope.

`tools/lean_accept.py` runs this by itself for every list. How a library is admitted: docs/agents/lean-libraries.md.
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# Mathlib and the packages it needs, by the first part of their module names
TRUSTED = ("Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "ImportGraph",
           "LeanSearchClient", "Plausible", "Cli")
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)", re.M)

DEFINITIONS = """
open Lean
def trusted : List Name := [%s]
/-- The constants of outside libraries in a statement. Our own definitions are opened, proofs are not. -/
partial def outside (env : Environment) (todo : List Name) (seen found : NameSet) : NameSet :=
  match todo with
  | [] => found
  | c :: rest =>
    if seen.contains c then outside env rest seen found else
    let seen := seen.insert c
    let home := ((env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!.getRoot).getD `Arche
    if trusted.contains home then outside env rest seen found
    else if home != `Arche then outside env rest seen (found.insert c)
    else match env.find? c with
      | some (.thmInfo i) => outside env (i.type.getUsedConstants.toList ++ rest) seen found
      | some (.inductInfo i) => outside env (i.type.getUsedConstants.toList ++ i.ctors ++ rest) seen found
      | some i =>
        let value := (i.value?.map fun v => v.getUsedConstants.toList).getD []
        outside env (i.type.getUsedConstants.toList ++ value ++ rest) seen found
      | none => outside env rest seen found
run_cmd
  let env ← getEnv
  for c in ([%s] : List Name) do
    let some i := env.find? c | throwError "no declaration {c}"
    let found := outside env i.type.getUsedConstants.toList {} {}
    logInfo m!"STATEMENT {c} USES {found.toList}"
"""


@cache
def source(lean: Path, module: str) -> tuple[str, Path] | None:
    """(package, file) of a module of a package that is not trusted."""
    root, path = module.split(".")[0], module.replace(".", "/") + ".lean"
    if root in TRUSTED:
        return None
    if root == "Arche":
        return ("Arche", lean / path) if (lean / path).exists() else None
    named = lean / ".lake/packages" / root
    for folder in [named] if (named / path).exists() else sorted((lean / ".lake/packages").glob("*")):
        if (folder / path).exists():
            return folder.name, folder / path
    return None


@cache
def imports(file: Path) -> tuple[str, ...]:
    return tuple(IMPORT.findall(file.read_text(encoding="utf-8", errors="ignore")))


def reached(lean: Path, module: str) -> set[str]:
    """The outside packages that our module imports, directly or through others of ours."""
    seen, stack, found = set(), [module], set()
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        place = source(lean, m)
        if place and place[0] != "Arche":
            found.add(place[0])
        elif place:
            stack += imports(place[1])
    return found


def run(lean: Path, *command: str, **more) -> subprocess.CompletedProcess:
    return subprocess.run([str(c) for c in command], cwd=lean, stderr=subprocess.PIPE, text=True,
                          **{"stdout": subprocess.PIPE, **more})


def verdict(answer: str, *more: str) -> list[str]:
    """What the JSON report of `lake check` or, with `more` of its steps, `lake comparator` objects to; [] if all accept."""
    try:
        said = json.loads(answer[answer.index("{"):])
    except ValueError:
        return [f"lake check gave no report: {answer[-500:]}"]
    kernels = said["report"].get("kernel_reports", {})
    steps = {**{f"kernel {k}": v for k, v in kernels.items()}, "axioms": said["report"].get("check_axioms", {}),
             **{name.replace("_", " "): said["report"].get(name, {}) for name in more}}
    bad = [f"{name}: {json.dumps(step.get('output'))[:600]}" for name, step in steps.items() if step.get("judgement") != "success"]
    if len(kernels) < 2:
        bad.append(f"only {len(kernels)} kernels ran")
    if said.get("judgement") != "accepted" and not bad:
        bad.append(f"lake check says {said.get('judgement')}")
    return bad


def problems(lean: Path, certificates: list[tuple[str, str]], at_once: int = 40) -> tuple[list[str], list[str]]:
    """(objections, notes for the reader) on (module, declaration) pairs. The modules must be built."""
    ours = {m: reached(lean, m) for m in sorted({m for m, _ in certificates})}
    certificates = sorted({(m, d) for m, d in certificates if ours[m]})
    if not certificates:
        return [], []
    bad, notes = [], [f"{len(certificates)} certificates lean on {', '.join(sorted(set().union(*ours.values())))}"]
    for start in range(0, len(certificates), at_once):  # one process may map only so many files
        some = certificates[start:start + at_once]
        more, said = examine(lean, some)
        bad += [f"{b}\n  among {', '.join(d for _, d in some)}" for b in more]
        if more:
            notes.append("  a checker that ran out of memory or disk refuses as well: if that may be so, ask again with nothing else running")
        notes += said
        if len(certificates) > at_once:
            print(f"{start + len(some)} of {len(certificates)}: {'not accepted' if more else 'accepted'}", flush=True)
    if not bad:
        notes.append("  checked again from nothing by every kernel that comes with Lean")
    return bad, notes


def examine(lean: Path, certificates: list[tuple[str, str]]) -> tuple[list[str], list[str]]:
    """Objections and notes on some certificates; in two halves if they import more files than one process may map."""
    bad, notes = together(lean, certificates)
    if len(certificates) > 1 and any("Cannot allocate memory" in b for b in bad):
        half = len(certificates) // 2
        (bad, notes), (more, said) = examine(lean, certificates[:half]), examine(lean, certificates[half:])
        return bad + more, notes + said
    return bad, notes


def together(lean: Path, certificates: list[tuple[str, str]]) -> tuple[list[str], list[str]]:
    modules, names = sorted({m for m, _ in certificates}), sorted({d for _, d in certificates})
    with tempfile.TemporaryDirectory() as folder:
        ask, export = Path(folder) / "ask.lean", Path(folder) / "export.ndjson"
        ask.write_text("import Lean\n" + "".join(f"import {m}\n" for m in modules) + DEFINITIONS % (
            ", ".join(f"`{t}" for t in TRUSTED), ", ".join(f"`{n}" for n in names)), encoding="utf-8")
        r = run(lean, "lake", "env", "lean", ask)
        uses = re.findall(r"STATEMENT (\S+)\s+USES\s+\[([^\]]*)\]", r.stdout)
        if r.returncode or len(uses) != len(names):
            return [f"cannot read the statements: {(r.stdout + r.stderr)[-1500:]}"], []
        notes = [f"  {name} speaks of {' '.join(found.split())}: read these definitions" for name, found in uses if found.strip()]
        tools = Path(run(lean, "lake", "env", "lean", "--print-prefix").stdout.strip()) / "bin"
        with open(export, "w", encoding="utf-8") as out:
            r = run(lean, "lake", "env", tools / "leanexport", *modules, "--", *names, stdout=out)
        if r.returncode:
            return [f"the export fails: {r.stderr[-1500:]}"], notes
        # what is checked here is data, not code, so where there is no sandbox the check still counts
        free = [] if shutil.which("bwrap") else ["--inadvisably-no-sandbox"]
        r = run(lean, "lake", "check", "--from-export", export, "--paranoid", "--json", *free)
        bad = verdict(r.stdout or r.stderr)
    return bad, notes


def attached(tree: Path) -> list[tuple[str, str]]:
    """(module, declaration) of every certificate that the library names."""
    found = set()
    for path in (tree / "library").rglob("*.yaml"):
        text = path.read_text(encoding="utf-8")
        for block in re.split(r"\blean:", text)[1:]:
            file = re.search(r"\bpath: *['\"]?(lean/[^\s'\",}]+)\.lean", block)
            name = re.search(r"\bdeclaration: *['\"]?([^\s'\",}]+)", block)
            if file and name and (tree / f"{file[1]}.lean").exists():
                found.add((file[1][len("lean/"):].replace("/", "."), name[1]))
    return sorted(found)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lists", type=Path, nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--tree", type=Path, default=ROOT)
    args = ap.parse_args()
    if not args.lists and not args.all:
        ap.error("name a list, or give --all")
    tree = args.tree.resolve()
    lean = tree / "lean"
    wanted = attached(tree) if args.all else []
    for path in args.lists:
        rows = [[x.strip() for x in line.split("|")] for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
        wanted += [(r[1][len("lean/"):-len(".lean")].replace("/", "."), r[2]) for r in rows]
    by_package = defaultdict(int)
    wanted = [(m, d) for m, d in wanted if reached(lean, m)]
    for m, _ in wanted:
        by_package[" and ".join(sorted(reached(lean, m)))] += 1
    print(f"{len(wanted)} certificates reach an outside library: " + (", ".join(f"{n} {p}" for p, n in by_package.items()) or "none"))
    if not wanted:
        return 0
    built = run(lean, "lake", "build", *sorted({m for m, _ in wanted}))
    if built.returncode:
        print("the build fails", (built.stdout + built.stderr)[-3000:], sep="\n")
        return 1
    bad, notes = problems(lean, wanted)
    print(*notes, sep="\n")
    print(*(["REJECTED", *bad] if bad else ["ACCEPTED"]), sep="\n")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
