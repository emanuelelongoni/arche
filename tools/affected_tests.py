"""Print the Python test files that a set of changed paths can affect.

    python3 tools/affected_tests.py                 # paths changed since origin/main
    python3 tools/affected_tests.py --run           # ...and run pytest on them
    python3 tools/affected_tests.py tools/source.py library/atoms/cone/mod.cone.chase.yaml

One line per test file. `tests` alone means the whole suite; no output means no
test is affected, so never paste the output into a bare pytest command: use --run.

The rules, in order, for each changed path:

1. `tests/conftest.py`, `schema/`, `.github/workflows/` and any path this file
   does not recognise select the whole suite.
2. A test file selects itself; a fixture selects the tests that name its folder.
3. `tools/x.py` selects the tests that name `x.py` or import `x`, directly or
   through another tool that imports it, and the tests that name no tool at all.
   Data read by one tool (`commission/`, `graph/`, `spec/`) counts as that tool.
4. Content (`library/`, `lean/`, `tests/*.lean`, `commission/coverage/`) selects
   only the tests whose text names the changed file: its atom ID or the ID's
   family (`mod.cone.`), its source unit, its cluster, or its Lean file. Most
   content changes select nothing.
5. `docs/`, `lessons/`, `web/`, `apps/`, `design/`, `.claude/` and Markdown select nothing.

Rule 4 is a text match, not proof of independence. The full suite still runs on
main twice a week (.github/workflows/validate.yml).
"""
import argparse
import importlib.util
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVERYTHING = ["tests"]
WHOLE_SUITE = ("tests/conftest.py", "schema/", ".github/workflows/")
NOTHING = ("docs/", "lessons/", "web/", "apps/", "design/", "authoring/", "jobs/", ".claude/", ".agents/",
           "LICENSE", "vercel.json", ".gitignore")
# Data that only one tool module reads: a change is a change to that module.
DATA = {"commission/": "commission", "graph/": "mmgraph", "spec/": "mmgraph"}
# This tool's own tests quote other tools and content as examples; they depend on neither.
OWN_TESTS = "tests/test_affected_tests.py"


def tool_graph(root):
    """Each tool module with every tool module it imports, directly or not."""
    sources = {path.stem: path.read_text(encoding="utf-8") for path in (root / "tools").glob("*.py")}
    direct = {name: {other for other in sources if other != name and re.search(
        rf"^\s*(?:import|from)\s+{other}\b", text, re.M)} for name, text in sources.items()}
    closure = {}
    for name in direct:
        seen, pending = {name}, [name]
        while pending:
            for other in direct[pending.pop()] - seen:
                seen.add(other)
                pending.append(other)
        closure[name] = seen
    return closure


def tools_used(text, closure):
    named = {name for name in closure if re.search(
        rf"(?<![\w.]){name}\.py\b|^\s*(?:import|from)\s+{name}\b", text, re.M)}
    return set().union(*(closure[name] for name in named)) if named else set()


def content_tokens(path):
    """Strings a test would contain if it depends on this content file."""
    parts, stem = path.split("/"), Path(path).stem
    if path.endswith(".md"):
        return []
    if path.startswith("library/atoms/"):
        segments = stem.removeprefix("x.").split(".")
        family = ".".join(segments[:2]) + "." if len(segments) > 2 else stem
        return [stem, family, "library/atoms/" + parts[2] + "/"]
    if path.startswith("library/clusters/"):
        return ["clusters/" + stem]
    if path.startswith(("library/sources/", "commission/coverage/")):
        return [stem]
    if path.startswith("library/"):
        return [parts[-1]]
    if path.startswith("tests/"):  # tests/swap_field.lean is cited by path or as Arche.SwapField.x
        return [path, "Arche." + "".join(word.capitalize() for word in re.split("[_-]", stem)) + "."]
    if path.endswith(".lean"):
        return [parts[-1], f"Arche.{stem}."]
    return [parts[-1]]


def select(changed, root=ROOT):
    """The sorted test files to run for these repo-relative paths, or EVERYTHING."""
    closure = tool_graph(root)
    tests = {path.relative_to(root).as_posix(): path.read_text(encoding="utf-8")
             for path in sorted((root / "tests").glob("test_*.py"))}
    uses = {name: tools_used(text, closure) for name, text in tests.items()}
    if OWN_TESTS in tests:
        uses[OWN_TESTS] = {"affected_tests"}
    chosen = set()

    def by_tool(module):
        chosen.update(name for name, used in uses.items() if module in used or not used)

    def by_text(tokens):
        chosen.update(name for name, text in tests.items()
                      if name != OWN_TESTS and any(t in text for t in tokens))

    for path in changed:
        path = path.strip().replace("\\", "/")
        if not path:
            continue
        if path.startswith(WHOLE_SUITE):
            return EVERYTHING
        if path.startswith("tests/"):
            if path in tests:
                chosen.add(path)
            elif path.startswith("tests/fixtures/") and path.count("/") > 2:
                by_text(["fixtures/" + path.split("/")[2]])
            elif path.endswith(".lean"):
                by_text(content_tokens(path))
            elif not re.fullmatch(r"tests/test_\w+\.py", path):  # not a deleted test
                return EVERYTHING
        elif path.startswith("tools/"):
            if Path(path).stem in closure:
                by_tool(Path(path).stem)
            elif path.endswith(".py") and (root / path).exists():
                return EVERYTHING  # a tool in a subfolder: not modelled here
            else:  # a deleted tool, or a data file kept beside the tools
                by_text([path.split("/")[-1]])
        elif path.startswith(("library/", "lean/", "commission/coverage/")):
            by_text(content_tokens(path))
        elif path.startswith(NOTHING) or ("/" not in path and path.endswith(".md")):
            continue
        else:
            for folder, module in DATA.items():
                if path.startswith(folder):
                    if not path.endswith(".md"):
                        by_tool(module)
                    break
            else:
                return EVERYTHING
    return sorted(chosen)


def changed_paths(base):
    """Committed, staged, unstaged and untracked changes since the merge base."""
    def git(*args):
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    fork = git("merge-base", base, "HEAD").strip()
    return sorted(set((git("diff", "--name-only", fork)
                       + git("ls-files", "--others", "--exclude-standard")).splitlines()))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="changed paths, relative to the repository root")
    parser.add_argument("--base", default="origin/main", help="compare with this ref when no paths are given")
    parser.add_argument("--run", action="store_true", help="run pytest on the selection")
    args = parser.parse_args()
    try:
        selection = select(args.paths or changed_paths(args.base))
    except subprocess.CalledProcessError as error:
        parser.error(error.stderr.strip() or str(error))
    if not args.run:
        print("\n".join(selection), end="\n" if selection else "")
        return
    if not selection:
        print("No Python test is affected by this change.")
        return
    command = [sys.executable, "-m", "pytest", "-q", *selection]
    if importlib.util.find_spec("xdist"):
        command += ["-n", "auto"]
    print(" ".join(command[1:]), flush=True)
    raise SystemExit(subprocess.run(command, cwd=ROOT).returncode)


if __name__ == "__main__":
    main()
