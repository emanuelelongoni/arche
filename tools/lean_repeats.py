#!/usr/bin/env python3
"""List lemmas that Archē's Lean files prove more than once, word for word.

    python3 tools/lean_repeats.py                                      # the whole library, largest first
    python3 tools/lean_repeats.py lean/Arche/Lessons/Matroids/Rado.lean   # copies that involve these files

A lemma that two files need belongs in one place: in `Shared.lean` of the folder, or in the file that
already has it, which the other one imports. Two proofs of one statement by different routes are not copies.
"""
import argparse
import collections
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
START = r"(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev)\s"
BLOCK = re.compile(rf"^{START}+(\S+)(.*?)(?=^\S|\Z)", re.M | re.S)


def proofs(path: Path) -> list[tuple[str, str, int]]:
    """Text without layout, name and number of lines of each declaration that has a proof."""
    text = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
    text = re.sub(r"--.*", "", text)
    out = []
    for m in BLOCK.finditer(text):
        body = re.sub(r"\s+", " ", m[2]).strip()
        if ":=" in body and len(body.split(":=", 1)[1]) > 150:
            out.append((body, m[1], m[0].strip().count("\n") + 1))
    return out


def repeats(files: list[Path]) -> list[tuple[int, list[tuple[str, str]]]]:
    groups: dict[str, dict] = collections.defaultdict(dict)
    size = {}
    for path in files:
        for body, name, lines in proofs(path):
            groups[body][str(path)] = name
            size[body] = lines
    found = [(size[b] * (len(g) - 1), sorted(g.items())) for b, g in groups.items() if len(g) > 1]
    return sorted(found, key=lambda x: -x[0])


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*", help="only copies that involve these files")
    ap.add_argument("-n", type=int, default=20, help="how many to print (default 20)")
    args = ap.parse_args()
    chosen = {str(Path(f).resolve()) for f in args.files}
    found = [g for g in repeats(sorted((ROOT / "lean/Arche").rglob("*.lean"))) if not chosen or chosen & {p for p, _ in g[1]}]
    print(f"{len(found)} proofs stand in more than one file; {sum(x[0] for x in found)} lines could go")
    for lines, places in found[:args.n]:
        print(f"{lines:5}  " + "  ".join(f"{Path(p).relative_to(ROOT / 'lean/Arche').with_suffix('')}:{name}" for p, name in places[:6]))


if __name__ == "__main__":
    main()
