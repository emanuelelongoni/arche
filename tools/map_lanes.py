"""List disjoint work for Astra. Read-only, no issue claims or edits."""
import argparse
import hashlib
import subprocess
from pathlib import Path


def lane(path):
    name = Path(path).stem
    if name.startswith("x."):
        # Keep the problem, answer and related proofs together.
        family = Path(path).parent.name
        return "practice-a" if hashlib.sha256(family.encode()).digest()[0] < 128 else "practice-b"
    return "groups" if name.startswith("grp.") else "other"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lane", choices=["groups", "other", "practice-a", "practice-b"])
    parser.add_argument("--ref", default="origin/claude/inquiry-uniform-fibres")
    a = parser.parse_args()
    sha = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", a.ref + "^{commit}"], text=True).strip()
    r = subprocess.run(["git", "grep", "-L", "^requires:", sha, "--", "library/atoms/*.yaml"], capture_output=True, text=True)
    if r.returncode not in (0, 1) or r.stderr:
        raise SystemExit(r.stderr or "Could not read the atom list")
    for item in r.stdout.splitlines():
        _, path = item.split(":", 1)
        if lane(path) == a.lane:
            print(sha, path, sep="\t")


if __name__ == "__main__":
    main()
