"""Print atoms by ID, or one field of them, without knowing their cluster.

    python3 tools/show_atom.py grp.cosets.lagrange                 # the whole record
    python3 tools/show_atom.py grp.cosets.lagrange --body          # the body only
    python3 tools/show_atom.py 'grp.cosets.lagrange*' --list       # matching IDs, with kind and title
    python3 tools/show_atom.py grp.cosets.lagrange --cited         # where it is cited: atoms and developments
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("ids", nargs="+", help="atom IDs; * matches any run of characters")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--body", action="store_true")
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--cited", action="store_true")
    args = parser.parse_args()
    paths = sorted({p for key in args.ids for p in (ROOT / "library/atoms").glob(f"*/{key}.yaml")})
    if not paths:
        sys.exit("no atom matches " + " ".join(args.ids))
    for path in paths:
        text = path.read_text(encoding="utf-8")
        atom = yaml.safe_load(text)
        if args.list:
            print(f"{atom['id']}\t{atom['kind']}\t{atom.get('title', '')}")
        elif args.body:
            print(f"# {atom['id']}\n\n{atom['body']}\n")
        elif args.cited:
            pattern = rf"(?<![\w.-]){re.escape(atom['id'])}(?![\w-]|\.[a-z])"
            hits = subprocess.run(["git", "grep", "-l", "-P", pattern, "--", "library/atoms", "library/developments"],
                                  cwd=ROOT, capture_output=True, text=True).stdout.split()
            print(f"# {atom['id']}\n" + "\n".join(h for h in hits if not h.endswith(f"/{atom['id']}.yaml")) + "\n")
        else:
            print(f"# {path.relative_to(ROOT)}\n\n{text}")
