"""Build single modules of TauCeti, Hex or Foundation, so that a certificate can import them.

    python3 tools/lean_library.py TauCeti.KnotTheory.PDCode.Trefoil HexRCF
    python3 tools/lean_library.py --count TauCeti.KnotTheory.PDCode.Trefoil     only say what it would build

Mathlib comes compiled. The others are pinned in lean/lakefile.toml, but they are compiled here,
module by module, when a certificate needs them. TauCeti is far too large to build whole, so the tool
first counts the files that are missing and refuses more than --limit of them. One build runs at a time:
several agents may share the packages. Lake decides what is really out of date; the count is an estimate.
"""
import argparse
import fcntl
import re
import subprocess
import sys
import time
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"
PACKAGES = LEAN / ".lake/packages"
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?((?:TauCeti|Hex|Foundation)\S*)", re.M)


def package(module: str) -> str:
    return "hex" if module == "Hex" else module.split(".")[0]


def source(module: str) -> Path:
    return PACKAGES / package(module) / (module.replace(".", "/") + ".lean")


def built(module: str) -> bool:
    return (PACKAGES / package(module) / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")).exists()


def closure(modules: list[str]) -> set[str]:
    """The modules of these libraries that these modules import, directly or not, with themselves."""
    seen, stack = set(), list(modules)
    while stack:
        m = stack.pop()
        if m not in seen and source(m).exists():
            seen.add(m)
            stack += IMPORT.findall(source(m).read_text(encoding="utf-8", errors="ignore"))
    return seen


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--count", action="store_true", help="only count what is missing")
    ap.add_argument("--limit", type=int, default=400, help="refuse to compile more files than this (default 400)")
    args = ap.parse_args()
    unknown = [m for m in args.modules if not re.match(r"(TauCeti|Hex|Foundation)", m) or not source(m).exists()]
    if unknown:
        print("no such module of TauCeti, Hex or Foundation:", *unknown)
        return 2
    need = closure(args.modules)
    missing = [m for m in need if not built(m)]
    print(f"{len(need)} modules needed, {len(missing)} not compiled yet")
    if args.count:
        return 0
    if len(missing) > args.limit:
        print(f"more than the limit of {args.limit}: look for a smaller module, or prove the lemma from Mathlib")
        return 3
    start = time.time()
    with open(LEAN / ".lake/library-build.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        r = subprocess.run(["nice", "-n", "10", "lake", "build", *args.modules], cwd=LEAN, capture_output=True, text=True)
    if r.returncode:
        print((r.stdout + r.stderr)[-3000:])
        print("FAILED: this module does not compile against our Mathlib; do without it")
        return 1
    print(f"READY after {time.time() - start:.0f} s: import {', '.join(args.modules)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
