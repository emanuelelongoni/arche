#!/usr/bin/env python3
"""Check that everything says what it rests on. The rules are in library/requires/README.md.

    python3 tools/requires.py            # the whole library: exit code 1 if something is missing or stands in a circle
    python3 tools/requires.py --report   # also counts, and the circles that only another proof than the first one goes round

It looks at three things:

- Entries have the field `requires`, empty if they need nothing. None is out of reach: an entry is within reach if all
  that it requires is, and, if it is a statement with proofs, if one of the proofs is. So a circle through the proof
  of a statement is found too, but not where another proof goes round it.
- Designed readings have `needs`, empty if they need nothing.
- Inquiries in chapters, treatises, subject pages, arcs, atlas pages and stories have a file
  library/requires/<kind>/<id>.yaml, and what it names is there.

It cannot see whether a list is right. That takes a reader.
"""
import re
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
# Where the texts of each kind stand, and how a chapter begins in them.
TEXTS = {"inquiry": ("library/inquiries/*/text.md", r"^# (.+)$"), "treatise": ("library/treatises/*.md", r"^## (.+)$"),
         "subject": ("library/subjects/*.md", r"^## (.+)$"), "arc": ("library/arcs/*.md", r"^## (.+)$"),
         "atlas": ("library/atlas/*.md", r"^## (.+)$"), "story": ("web/components/days/stories/*.tsx", None)}
# Entries without `requires` on purpose: a definition and a theorem stand in one entry, and a full list would close a circle
# until it is split (item 7 of library/PREREQUISITES.md).
WAITING = {"grp.series.minimal-normal-subgroup-exists", "grp.series.minimal-normal-subgroups-commute"}
FIELDS = {"reading", "atom", "known", "from", "light", "reason"}


def load(path):
    return yaml.load(path.read_text(encoding="utf-8"), LOADER)


def out_of_reach(atoms):
    """The entries that nobody can reach, because each way to them comes back to where it began."""
    proofs = defaultdict(list)
    for key, atom in atoms.items():
        if "proves" in atom:
            proofs[atom["proves"]].append(key)
    needs = {key: {row["atom"] for row in atom.get("requires") or []} - {key, atom.get("proves")} for key, atom in atoms.items()}
    waits, users = {key: len(rows) for key, rows in needs.items()}, defaultdict(list)
    for key, rows in needs.items():
        for target in rows:
            users[target].append(key)
    reached, listed = set(), set()  # `listed`: all that it requires is within reach, and maybe no proof yet
    todo = [key for key, count in waits.items() if not count]

    def reach(key):
        if key not in reached:
            reached.add(key)
            for user in users[key]:
                waits[user] -= 1
                if not waits[user]:
                    todo.append(user)
    while todo:
        key = todo.pop()
        listed.add(key)
        target = atoms[key].get("proves")
        if target:
            reach(key)
            if target in listed:
                reach(target)
        elif not proofs[key] or any(proof in reached for proof in proofs[key]):
            reach(key)
    return {key: sorted(needs[key] - reached) for key in atoms if key not in reached}


def entries(atoms):
    faults = [f"{key}: says nothing about what it rests on (`requires`)" for key, atom in sorted(atoms.items()) if "requires" not in atom and key not in WAITING]
    lost = out_of_reach(atoms)
    faults += [f"{key}: out of reach, for it leads back to itself through {', '.join(rows) if rows else 'each of its proofs'}" for key, rows in sorted(lost.items())]
    return faults


def readings(root=ROOT):
    return [f"{path.stem}/{reading['id']}: the design does not say what the reading needs (`needs`)"
            for path in sorted((root / "docs/proposals/levels/designs").glob("*.yaml"))
            for reading in load(path).get("readings", []) if "needs" not in reading]


def texts(root=ROOT):
    """{(kind, id): its chapters, or None if it has none}"""
    found = {}
    for kind, (places, chapter) in TEXTS.items():
        for path in sorted(root.glob(places)):
            name = path.parent.name if path.name == "text.md" else path.stem
            if name != "README":
                found[kind, name] = [x.strip() for x in re.findall(chapter, path.read_text(encoding="utf-8"), re.M)] if chapter else None
    return found


def levels(atoms, root=ROOT):
    faults, there = [], texts(root)
    known = load(root / "library/requires/known.yaml")
    files = {(path.parent.name, path.stem): path for path in sorted((root / "library/requires").glob("*/*.yaml"))}
    faults += [f"library/requires/{kind}/{name}.yaml is missing: what does this text rest on?" for kind, name in there if (kind, name) not in files]
    for (kind, name), path in files.items():
        where = path.relative_to(root).as_posix()
        if kind not in TEXTS:
            faults.append(f"{where}: no such kind, there are {', '.join(TEXTS)}")
            continue
        rows = load(path)
        if not isinstance(rows, list):
            faults.append(f"{where}: must be a list, `[]` if the text needs nothing")
            continue
        seen = set()
        for number, row in enumerate(rows, 1):
            aim = [(key, row[key]) for key in ("reading", "atom", "known") if key in row] if isinstance(row, dict) else []
            if len(aim) != 1 or set(row) - FIELDS or not str(row.get("reason") or "").strip() or row.get("light", True) is not True:
                faults.append(f"{where}: item {number} has not the form of library/requires/README.md")
                continue
            (what, target), chapter = aim[0], row.get("from")
            if (what, target) in seen:
                faults.append(f"{where}: {target} is listed twice")
            seen.add((what, target))
            if what == "reading" and not (root / "library/developments" / f"{target}.md").exists():
                faults.append(f"{where}: no written reading {target}")
            if what == "atom" and target not in atoms:
                faults.append(f"{where}: no entry {target}")
            if what == "known" and target not in known:
                faults.append(f"{where}: {target} is not in library/requires/known.yaml")
            # A list may come before its text, which then stands in an open pull request.
            if chapter is not None and (kind, name) in there and chapter not in (there[kind, name] or []):
                faults.append(f"{where}: no chapter is called {chapter!r}")
    return faults


def by_another_proof(atoms):
    """Circles through the first of the proofs of each statement, which another proof goes round."""
    first = {}
    for key, atom in sorted(atoms.items()):
        if "proves" in atom:
            first.setdefault(atom["proves"], key)
    kept = {key: atom for key, atom in atoms.items() if "proves" not in atom or first[atom["proves"]] == key}
    left = set(out_of_reach(kept))
    while True:  # an entry that no other one of them uses only waits behind a circle
        used = {row["atom"] for key in left for row in kept[key].get("requires") or [] if row["atom"] != kept[key].get("proves")}
        used |= {first[key] for key in left if key in first}
        if left <= used:
            return sorted(key for key in left if key in first)
        left &= used


def main(argv):
    files = sorted((ROOT / "library/atoms").glob("*/*.yaml"))
    with ProcessPoolExecutor() as pool:
        atoms = {path.stem: atom for path, atom in zip(files, pool.map(load, files, chunksize=200))}
    faults = entries(atoms) + readings() + levels(atoms)
    if "--report" in argv:
        said = sum("requires" in atom for atom in atoms.values())
        print(f"{said} of {len(atoms)} entries say what they rest on, with {sum(len(a.get('requires') or []) for a in atoms.values())} links")
        early = [f"{path.parent.name}/{path.stem}" for path in sorted((ROOT / "library/requires").glob("*/*.yaml")) if (path.parent.name, path.stem) not in texts()]
        print(f"{len(early)} lists came before their text: {', '.join(early)}")
        only = by_another_proof(atoms)
        print(f"{len(only)} statements stand in or between circles through first proofs, and another proof goes round each: {', '.join(only)}")
    print("\n".join(faults[:200] + ([f"... and {len(faults) - 200} more"] if len(faults) > 200 else [])) or "everything says what it rests on")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
