#!/usr/bin/env bash
# Make Lean and the pinned Mathlib ready on a fresh Linux machine, for example a Claude Code cloud session.
#
#   bash tools/cloud_lean.sh            inside a checkout: installs what is missing, then links the packages
#   (cd arche && bash tools/cloud_lean.sh) || true              as an environment's setup script, which runs beside the checkout
#
# The packages live in $ARCHE_LEAN (default /opt/arche-lean), so a cached environment keeps them.
# Hosts needed: github.com and its download hosts, and cache.mathlib.org.
set -uo pipefail
REPO=https://github.com/emanuelelongoni/arche.git
STORE=${ARCHE_LEAN:-/opt/arche-lean}
BRANCH=${1:-claude/inquiry-uniform-fibres}
say() { echo "[cloud_lean] $*"; }
fail() { say "FAILED: $*"; exit 1; }

here=$(git rev-parse --show-toplevel 2>/dev/null || true)
[ -n "$here" ] && [ -f "$here/lean/lean-toolchain" ] || here=""

mkdir -p "$STORE" 2>/dev/null || { STORE=$HOME/.arche-lean; mkdir -p "$STORE" || fail "no place for the packages"; }
src=$here
if [ -z "$src" ]; then
  src=$STORE/checkout
  [ -d "$src/.git" ] || git clone -q --depth 1 --branch "$BRANCH" "$REPO" "$src" || fail "clone of $BRANCH"
fi

export PATH="$HOME/.elan/bin:$PATH"
toolchain=$(cat "$src/lean/lean-toolchain")
if ! command -v elan >/dev/null; then
  say "installing elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none >/dev/null || fail "elan"
fi
grep -qs '.elan/bin' "$HOME/.bashrc" || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.bashrc"
elan toolchain list | grep -q "${toolchain##*:}" || { say "installing $toolchain"; elan toolchain install "$toolchain" || fail "toolchain"; }
python3 -c 'import yaml' 2>/dev/null || python3 -m pip install -q --break-system-packages pyyaml pytest 2>/dev/null || python3 -m pip install -q pyyaml pytest || say "install pyyaml by hand"

# the fence for building and checking outside libraries (tools/lean_library.py, tools/lean_outside.py)
command -v bwrap >/dev/null || { [ "$(id -u)" = 0 ] && command -v apt-get >/dev/null &&
  { apt-get update && apt-get install -y bubblewrap; } >/dev/null 2>&1; } || say "no bubblewrap: outside libraries are built without a fence"

work=$STORE/lean
mkdir -p "$work/.lake/packages"
cp "$src"/lean/lakefile.toml "$src"/lean/lean-toolchain "$src"/lean/lake-manifest.json "$work"/
mark=$(cat "$work/lake-manifest.json" "$work/lean-toolchain" | cksum | cut -d' ' -f1)
if [ "$(cat "$STORE/ready" 2>/dev/null)" != "$mark" ]; then
  say "fetching the pinned packages"
  python3 - "$work" <<'P' || say "that failed; Lake will clone the packages itself, which takes longer"
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
work = Path(sys.argv[1])
def get(p):
    if p.get("type") != "git":
        return
    d = work / ".lake/packages" / p["name"].strip("«»")
    run = lambda *a: subprocess.run(["git", "-C", str(d), *a], capture_output=True, text=True)
    if d.exists() and run("rev-parse", "HEAD").stdout.strip() == p["rev"]:
        return
    d.mkdir(parents=True, exist_ok=True)
    run("init", "-q")
    run("remote", "remove", "origin")
    run("remote", "add", "origin", p["url"])
    for _ in range(3):
        if run("fetch", "-q", "--depth", "1", "origin", p["rev"]).returncode == 0:
            break
    else:
        raise SystemExit(f"cannot fetch {p['name']}")
    if run("checkout", "-q", "--force", "FETCH_HEAD").returncode:
        raise SystemExit(f"cannot check out {p['name']}")
with ThreadPoolExecutor(8) as ex:
    list(ex.map(get, json.loads((work / "lake-manifest.json").read_text())["packages"]))
P
  say "downloading Mathlib's compiled files"
  (cd "$work" && lake exe cache get) || fail "Mathlib cache (is cache.mathlib.org an allowed domain?)"
  echo "$mark" > "$STORE/ready"
fi

project=$work
if [ -n "$here" ]; then
  mkdir -p "$here/lean/.lake"
  if [ ! -e "$here/lean/.lake/packages" ]; then ln -s "$work/.lake/packages" "$here/lean/.lake/packages"; fi
  project=$here/lean
fi
echo 'import Mathlib.Tactic.NormNum.Prime
example : Nat.Prime 7 := by norm_num' > "$STORE/try.lean"
(cd "$project" && lake env lean "$STORE/try.lean") || fail "the test file does not compile against Mathlib"
say "ready"
