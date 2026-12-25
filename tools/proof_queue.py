#!/usr/bin/env python3
"""Order the queue of the programme on illuminating proofs, and look for new entries.

    python3 tools/proof_queue.py               the queue, first entry first
    python3 tools/proof_queue.py --candidates  the forty proved statements that weigh most, for choosing entries

The weight of a theorem is w * sqrt(1 + u): w is the number of words in its shortest recorded proof, and u the
number of other atoms that require the theorem. A long proof that much rests on comes first. The weight says
where a better proof would be worth having. It does not say that there is one.

The queue is docs/proposals/illuminating-proofs/queue.yaml, and its README says how an entry gets in.
"""
from __future__ import annotations

import argparse
import math
from collections import defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
QUEUE = ROOT / "docs/proposals/illuminating-proofs/queue.yaml"
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


def load_atoms() -> list[dict]:
    paths = sorted((ROOT / "library/atoms").glob("*/*.yaml"))
    return [yaml.load(path.read_text(encoding="utf-8"), LOADER) for path in paths]


def weigh(atoms: list[dict]) -> dict[str, dict]:
    """For each proved statement: the weight, the words of its shortest proof, its users, its number of proofs."""
    words, users = defaultdict(list), defaultdict(set)
    for atom in atoms:
        if atom["kind"] == "proof":
            words[atom["proves"]].append(len(atom["body"].split()))
        for need in atom.get("requires") or []:
            # The proofs, comparisons and parts of a statement carry its id as a prefix. They are not users.
            if not atom["id"].startswith(need["atom"] + "."):
                users[need["atom"]].add(atom["id"])
    return {
        target: {
            "weight": round(min(lengths) * math.sqrt(1 + len(users[target]))),
            "words": min(lengths),
            "users": len(users[target]),
            "proofs": len(lengths),
        }
        for target, lengths in words.items()
    }


def load_queue() -> list[dict]:
    return yaml.safe_load(QUEUE.read_text(encoding="utf-8"))["entries"]


def ordered(entries: list[dict], weights: dict[str, dict]) -> list[dict]:
    return sorted(entries, key=lambda entry: (-weights[entry["theorem"]]["weight"], entry["theorem"]))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--candidates", action="store_true")
    args = parser.parse_args()
    weights = weigh(load_atoms())
    questions = {}
    if args.candidates:
        names = sorted(weights, key=lambda name: (-weights[name]["weight"], name))[:40]
    else:
        entries = [entry for entry in load_queue() if entry["state"] == "waiting"]
        questions = {entry["theorem"]: entry["question"] for entry in entries}
        names = [entry["theorem"] for entry in ordered(entries, weights)]
    print("weight  words  users  proofs  theorem")
    for name in names:
        row = weights[name]
        print(f"{row['weight']:6}  {row['words']:5}  {row['users']:5}  {row['proofs']:6}  {name}")
        if name in questions:
            print(f"{'':31}{questions[name].strip()}")


if __name__ == "__main__":
    main()
