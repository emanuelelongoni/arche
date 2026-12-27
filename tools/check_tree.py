"""Refuse two things no branch should carry: merge conflict markers and home-directory paths.

    python3 tools/check_tree.py              # the files staged for commit (the pre-commit hook)
    python3 tools/check_tree.py --base REF   # the files changed since REF (tools/check.py)

To use it as a pre-commit hook in a clone or worktree: git config core.hooksPath .githooks
"""
import argparse
import re
import subprocess
import sys

HOME = re.compile(r"/(?:Users|home)/[A-Za-z0-9._-]+/")
SELF = ("tools/check_tree.py", "tests/test_check_tree.py")


def problems(path, text):
    found = []
    if path in SELF:
        return found
    if re.search(r"^<<<<<<< \S", text, re.M) and re.search(r"^>>>>>>> \S", text, re.M):
        found.append("merge conflict markers")
    hit = HOME.search(text)
    if hit and not hit.group(0).startswith(("/home/runner/", "/Users/runner/")):
        found.append(f"a home-directory path ({hit.group(0)}…)")
    return found


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", help="check the files changed since this commit, not the staged ones")
    args = parser.parse_args()
    names = git("diff", "--name-only", "--diff-filter=AM", args.base, "HEAD") if args.base else \
        git("diff", "--cached", "--name-only", "--diff-filter=AM")
    failed = False
    for path in names.splitlines():
        try:
            text = git("show", f"HEAD:{path}" if args.base else f":{path}")
        except (subprocess.CalledProcessError, UnicodeDecodeError):
            continue  # a binary file, or one that is gone
        for problem in problems(path, text):
            print(f"{path}: {problem}")
            failed = True
    sys.exit(1 if failed else 0)
