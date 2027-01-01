"""Build single modules of TauCeti, Hex, Foundation or another outside library, so that a certificate can import them.

    python3 tools/lean_library.py TauCeti.KnotTheory.PDCode.Trefoil HexRCF
    python3 tools/lean_library.py --count TauCeti.KnotTheory.PDCode.Trefoil     only say what it would build

Mathlib comes compiled. The others are pinned in lean/lakefile.toml, but they are compiled here,
module by module, when a certificate needs them. TauCeti is far too large to build whole, so the tool
first counts the files that are missing and refuses more than --limit of them. One build runs at a time:
several agents may share the packages. Lake decides what is really out of date; the count is an estimate.

Compiling Lean runs code of the library. Where bubblewrap is installed (`bwrap`, on Linux) the build therefore has
no network, sees no tokens and no home folder, and can write only to the packages and to our own build folder.
"""
import argparse
import fcntl
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_outside  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PACKAGES = LEAN / ".lake/packages"


def source(module: str) -> Path | None:
    """The file of a module of an outside library; None for ours, Mathlib's, and what does not exist."""
    place = lean_outside.source(LEAN, module)
    return place[1] if place and place[0] != "Arche" else None


def built(module: str) -> bool:
    folder = PACKAGES / lean_outside.source(LEAN, module)[0]
    return (folder / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")).exists()


def closure(modules: list[str]) -> set[str]:
    """The modules of these libraries that these modules import, directly or not, with themselves."""
    seen, stack = set(), list(modules)
    while stack:
        m = stack.pop()
        if m not in seen and source(m):
            seen.add(m)
            stack += lean_outside.imports(source(m))
    return seen


def fenced(command: list[str]) -> tuple[list[str], dict]:
    """(command, environment) for a build that may run code we have not read."""
    kept = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME")}
    if not shutil.which("bwrap"):
        return command, kept
    home, elan = Path.home(), Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    again = [arg for p in (elan, ROOT) for arg in ("--ro-bind", str(p), str(p))]
    write = [arg for p in ((LEAN / ".lake").resolve(), PACKAGES.resolve()) for arg in ("--bind", str(p), str(p))]
    return ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--tmpfs", str(home),
            *again, *write, "--unshare-net", "--unshare-pid", "--die-with-parent", "--chdir", str(LEAN), *command], kept


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--count", action="store_true", help="only count what is missing")
    ap.add_argument("--limit", type=int, default=400, help="refuse to compile more files than this (default 400)")
    args = ap.parse_args()
    unknown = [m for m in args.modules if not source(m)]
    if unknown:
        print("no such module of an outside library:", *unknown)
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
        command, environment = fenced(["nice", "-n", "10", "lake", "build", *args.modules])
        r = subprocess.run(command, cwd=LEAN, env=environment, capture_output=True, text=True)
    if r.returncode:
        print((r.stdout + r.stderr)[-3000:])
        print("FAILED: this module does not compile against our Mathlib; do without it")
        return 1
    print(f"READY after {time.time() - start:.0f} s: import {', '.join(args.modules)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
