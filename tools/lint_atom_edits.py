"""Compare the atoms a branch adds or edits with their earlier versions, and report what an edit broke.

    python3 tools/lint_atom_edits.py                  # against the merge base with origin/main
    python3 tools/lint_atom_edits.py --base origin/claude/inquiry-uniform-fibres
    python3 tools/lint_atom_edits.py --base HEAD^1    # in CI, on a merge commit on main

Two kinds of finding. An ERROR is wrong whatever the intent, and the exit code is 1.
A REVIEW finding is a change that is sometimes right: the writer says why in the pull
request, under "Edit lint", or undoes it. Paste the table into the pull request.

Rules that read one atom apply to atoms that record a `title`, which is how an atom
written to library/CONTRACT.md is told from an inherited one. Rules that compare an
edit with its base apply to every edited atom, and so does the rule against calling a
proof by a letter.
"""
import argparse
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
POSITIONAL = re.compile(
    r"\b(?:(?:see|shown|as|stated|proved|given|displayed|described|mentioned|noted|defined|listed) (?:above|below)"
    r"|the (?:above|foregoing)\b|Exercise \d|Proof [A-Z]\b"
    r"|(?:the|this) (?:last|previous|preceding) (?:step|proof|section|exercise|problem|lemma|theorem|example|part))",
    re.I)
PROOF_LETTER = re.compile(r"\bProofs?\s+[A-H]\b")
DANGLING = re.compile(r"\b(?:grp\.[a-z-]+|tech|x\.grp\.[a-z-]+)\.(?![a-z0-9])")
STEP_NUMBER = re.compile(r"\b[Ss]teps? \d")
STOCK_LIMIT = 4      # the same reason on this many changed atoms is a template, not a reason
SHRINK = 0.75        # a body under this share of its former words is reported
SHRINK_FLOOR = 60    # ...unless it had fewer words than this


def git(*args, root=ROOT):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True, check=True).stdout


def words(atom):
    return len((atom or {}).get("body", "").split())


def refs(text):
    return set(re.findall(r"\[\[([^\]|#]+)", text or ""))


def flat(atom):
    return " ".join(str(value) for value in (atom or {}).values())


def reasons(atom):
    target = atom.get("proves") or atom.get("solves")
    for field in ("parts", "requires", "relations"):
        for row in atom.get(field) or []:
            # A proof needs its statement, and a solution its problem, for the same reason every time.
            if row.get("reason") and not (field == "requires" and row.get("atom") == target):
                yield field, row["reason"]
    for row in atom.get("techniques") or []:
        if row.get("citation"):
            yield "techniques", row["citation"]


def earlier(base, paths, root=ROOT):
    """The text of each path at base, from one git process instead of one for each file."""
    got = subprocess.run(["git", "cat-file", "--batch"], cwd=root, capture_output=True, check=True,
                         input="".join(f"{base}:{path}\n" for path in paths).encode()).stdout
    texts, at = {}, 0
    for path in paths:
        end = got.index(b"\n", at)
        size = int(got[at:end].split()[-1])
        texts[path] = got[end + 1:end + 1 + size].decode()
        at = end + size + 2
    return texts


def named(text):
    """Every ID that a text could name: a run of ID characters, or its start before a full stop that ends a sentence."""
    ids = set()
    for run in re.findall(r"(?<![\w.-])[\w.-]+", text):
        ids.add(run)
        ids.update(run[:m.start()] for m in re.finditer(r"\.(?![a-z])", run))
    return ids


def lint(new, old, shown=None):
    """Findings for one branch.

    new: {atom id: atom} for every atom the branch adds or edits. old: the base version of
    each edited one. shown: {atom id: developments that show or cite it}.
    """
    errors, review = [], []
    stock = defaultdict(set)
    bodies = defaultdict(list)
    for key, atom in sorted(new.items()):
        body = atom.get("body", "")
        before = old.get(key)
        if words(atom) >= 40:
            bodies[body].append(key)
        earlier = set(reasons(before)) if before else set()
        for field, reason in reasons(atom):
            if (field, reason) not in earlier:
                stock[field, reason].add(key)
        hit = DANGLING.search(flat(atom))
        if hit and not DANGLING.search(flat(before)):
            errors.append((key, "dangling-prefix", f"'{hit.group(0)}' is a cluster prefix with no atom after it"))
        hit = PROOF_LETTER.search(flat(atom))
        if hit:
            errors.append((key, "proof-letter", f"'{hit.group(0)}': a letter tells the reader nothing; "
                           "say what the proof does (“the counting proof”) or give its established name"))

        if "title" in atom:
            hit = POSITIONAL.search(body)
            if hit:
                errors.append((key, "positional", f"'{hit.group(0)}': name the atom with [[id]], not its position"))
            if atom["kind"] == "proof":
                argument, parts = body, atom.get("parts") or []
                if parts and parts[-1]["id"] == "remarks":  # remarks may follow the square, nothing else may
                    argument = body.split(f"*{parts[-1]['title']}*")[0]
                if not argument.rstrip().endswith(r"$\blacksquare$") or body.count(r"$\blacksquare$") != 1:
                    errors.append((key, "square", r"one $\blacksquare$, closing the argument; only a last part `remarks` may follow it"))
            prose = re.sub(r"(?m)^\*[^*\n]+\*[ \t]*$", "", body).strip()
            if atom.get("gist") and atom["gist"].strip() == re.split(r"(?<=[.!?])\s", prose, maxsplit=1)[0].strip():
                errors.append((key, "gist", "the gist repeats the first sentence of the body"))
            headed = len(re.findall(r"(?m)^\*Step \d+\.\*", body))
            if headed and atom.get("steps") and headed != len(atom["steps"]):
                errors.append((key, "steps", f"the body has {headed} step headings and `steps` records {len(atom['steps'])}"))
            for row in atom.get("hypotheses") or []:
                hit = STEP_NUMBER.search(row.get("note", ""))
                if hit:
                    errors.append((key, "step-number", f"a hypothesis note says '{hit.group(0)}'; name a step by its id"))
            for row in atom.get("exercises") or []:
                if (new.get(row["atom"]) or {}).get("kind") in {"problem", "solution"} or row["atom"].startswith("x."):
                    errors.append((key, "exercises", f"exercises {row['atom']}, a problem, where it should name what is trained"))

        if "title" in atom:
            linked = {row.get("atom") or row.get("target") for field in ("requires", "relations", "techniques", "exercises")
                      for row in atom.get(field) or []} | {atom.get(f) for f in ("proves", "solves", "refutes", "about", "object")} | set(atom.get("components") or []) | set(atom.get("compares") or [])
            loose = refs(body) - linked - {key} - (refs(before.get("body")) if before else set())
            if loose:
                review.append((key, "unlinked", "mentioned in the body but in no requires or relation: " + ", ".join(sorted(loose))))

        if before is None:
            continue
        if "**Answer" in before.get("body", "") and "Answer" not in body:
            errors.append((key, "answer", "the Answer paragraph of the earlier version is gone"))
        if words(before) >= SHRINK_FLOOR and words(atom) < SHRINK * words(before):
            review.append((key, "shrunk", f"body went from {words(before)} words to {words(atom)}"))
        lost = refs(before.get("body")) - refs(body) - refs(atom.get("gist"))
        if lost:
            review.append((key, "references", "no longer mentions " + ", ".join(sorted(lost))))
        gone = set()
        for field in ("steps", "parts"):
            gone |= {row["id"] for row in before.get(field) or []} - {row["id"] for row in atom.get(field) or []}
        if gone:
            review.append((key, "ids", "removed step or part ids: " + ", ".join(sorted(gone))))
        instances = [set((a.get("details") or {}).get("instances") or []) for a in (before, atom)]
        if instances[0] - instances[1]:
            review.append((key, "instances", "dropped instances: " + ", ".join(sorted(instances[0] - instances[1]))))
        if (shown or {}).get(key) and body != before.get("body"):
            review.append((key, "shown", "body changed; re-read it where it is shown: " + ", ".join(sorted(shown[key]))))

    for keys in bodies.values():
        if len(keys) > 1:
            errors.append((keys[0], "duplicate", "same body as " + ", ".join(keys[1:])))
    for (field, reason), keys in sorted(stock.items()):
        if len(keys) >= STOCK_LIMIT:
            errors.append((sorted(keys)[0], "stock", f"the same {field} text on {len(keys)} atoms: “{reason[:70]}”"))
    return errors, review


def collect(base, root=ROOT):
    base = git("merge-base", base, "HEAD", root=root).strip()
    new, old, edited = {}, {}, {}
    for line in git("diff", "--name-status", "--no-renames", base, "--", "library/atoms", root=root).splitlines():
        status, path = line.split("\t")
        if status == "D" or not path.endswith(".yaml"):
            continue
        atom = yaml.load((root / path).read_text(encoding="utf-8"), Loader=LOADER)
        new[atom["id"]] = atom
        if status == "M":
            edited[path] = atom["id"]
    for path, text in earlier(base, list(edited), root).items():
        old[edited[path]] = yaml.load(text, Loader=LOADER)
    shown = defaultdict(set)
    home = root / "library/developments"
    for page in home.glob("**/*"):
        if page.suffix in {".md", ".yaml"} and page.name != "README.md":
            text = page.read_text(encoding="utf-8")
            for key in named(text) & new.keys():
                shown[key].add(page.relative_to(home).parts[0].removesuffix(".md"))
    return new, old, shown


def table(rows):
    print("| Atom | Rule | Finding |\n|---|---|---|")
    for key, rule, text in sorted(rows):
        print(f"| `{key}` | {rule} | {text} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main", help="the branch or commit the work started from")
    args = parser.parse_args()
    new, old, shown = collect(args.base)
    errors, review = lint(new, old, shown)
    print(f"{len(new)} atoms added or edited ({len(old)} edited): {len(errors)} errors, {len(review)} to review\n")
    if errors:
        print("ERRORS\n")
        table(errors)
        print()
    if review:
        print("TO REVIEW: explain each in the pull request under “Edit lint”, or undo it\n")
        table(review)
    sys.exit(1 if errors else 0)
