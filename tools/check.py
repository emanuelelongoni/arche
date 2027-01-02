"""Run the checks that a change needs, in the session that made it. GitHub runs none of them on a pull request.

    python3 tools/check.py                       # everything this branch needs, compared with origin/main
    python3 tools/check.py --base origin/claude/inquiry-uniform-fibres
    python3 tools/check.py --record              # ...and write the result into the open pull request
    python3 tools/check.py --only lean           # one part: content, tests, lean or web
    python3 tools/check.py --evidence           # save a local JSON record in build/checks
    python3 tools/check.py --full                # all Python tests and all of Lean (hours without an earlier build)

What each part does:

- content: the validators and linters on the whole library, some 30 seconds together.
- tests: the Python tests that the change can affect (tools/affected_tests.py).
- lean: builds each changed module, every module that imports one, and each module that a changed atom,
  page or drill names; then asks Lean for every declaration that the library names in them. Changed certificates
  that lean on an outside library are checked by every kernel of Lean (tools/lean_outside.py). Other modules
  cannot have changed. A new toolchain or package version builds everything.
- web: only for a change in web/: types, tests, the build, and every page of the built site.

What it does not see: two modules, both sound, that give the same name to different things. Only a build of
all of Lean finds that; GitHub makes one twice a week (.github/workflows/validate.yml).
"""
import argparse
from importlib import metadata
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_outside  # noqa: E402
from affected_tests import changed_paths  # noqa: E402
from lean_accept import forbidden_words, in_parts  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
REPO = "emanuelelongoni/arche"
MARK = "**Checks in the session:**"
PARTS = ("content", "tests", "lean", "web")
PINS = {"lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(Arche(?:\.\w+)*)[ \t]*$", re.M)
PATH = r"path: ['\"]?(lean/\S+?\.lean)['\"]?"
NAME = r"declaration: ['\"]?([^\s'\"]+)['\"]?"
NAMED = re.compile(rf"^\s*(?:- )?(?:{PATH}\s*\n\s*{NAME}|{NAME}\s*\n\s*{PATH})\s*$", re.M)


# ---- which Lean modules a change concerns ----

def module(path):
    return path[len("lean/"):-len(".lean")].replace("/", ".")


def only_imports(text):
    """A file that only gathers others: rebuilding it would build them all."""
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    return not re.sub(r"^\s*(?:(?:public |meta )*import .*|module)\s*$", "", text, flags=re.M).strip()


def names_in(text):
    """The pairs (file, declaration) that an entry or a drill names."""
    return {(before or last, after or first) for before, after, first, last in NAMED.findall(text)}


def lean_scope(changed, root=ROOT, earlier=lambda path: ""):
    """(modules to build, the declarations to ask each for, imports of ours that lead nowhere).

    `earlier` gives the text that a file had at the fork. What an atom named there already was checked then, so a change of
    its other fields asks for no build."""
    texts = {path.relative_to(root).as_posix(): path.read_text(encoding="utf-8")
             for path in [root / "lean/Arche.lean", *sorted((root / "lean/Arche").rglob("*.lean"))] if path.exists()}
    names = {module(path) for path in texts}
    importers, gathers, broken = defaultdict(set), set(), []
    for path, text in texts.items():
        if only_imports(text):
            gathers.add(module(path))
        for other in IMPORT.findall(text):
            importers[other].add(module(path))
            if other not in names:
                broken.append(f"{path} imports {other}, which does not exist")
    named = defaultdict(set)
    chosen = {module(path) for path in changed if path in texts}
    for path in (root / "library").rglob("*.yaml"):
        relative = path.relative_to(root).as_posix()
        now = names_in(path.read_text(encoding="utf-8"))
        for file, declaration in now:
            named[module(file)].add(declaration)
        if now and relative in changed:
            chosen |= {module(file) for file, _ in now - names_in(earlier(relative))}
    # A module that was deleted concerns those that still import it: `broken` names them.
    pending = [name for name in chosen if name not in gathers]
    build = set(pending)
    while pending:
        for name in importers[pending.pop()] - build - gathers:
            build.add(name)
            pending.append(name)
    return sorted(build), {name: sorted(named[name]) for name in sorted(build) if named[name]}, broken


def gaps(changed, root=ROOT):
    """Lean only warns of `sorry`, so that a build passes with it."""
    return [f"{path}: {word}" for path in sorted(changed)
            if path.startswith("lean/Arche") and path.endswith(".lean") and (root / path).exists()
            for word in forbidden_words((root / path).read_text(encoding="utf-8"))
            if word in ("sorry", "admit", "native_decide", "axiom")]


# ---- running ----

def run(command, cwd=ROOT, **options):
    """(passed, output, seconds)"""
    start = time.time()
    done = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **options)
    return done.returncode == 0, done.stdout, time.time() - start


class Report:
    def __init__(self):
        self.failed, self.passed, self.steps = [], [], []

    def add(self, name, result):
        good, output, seconds = result
        self.steps.append(dict(name=name, passed=good, seconds=round(seconds, 3)))
        print(f"{'ok  ' if good else 'FAIL'} {name} ({seconds:.0f} s)", flush=True)
        if not good:
            print("\n".join("     " + line for line in output.strip().splitlines()[-60:]), flush=True)
        (self.passed if good else self.failed).append(name)
        return good


def content(report, fork, full):
    py = lambda *words: [sys.executable, *words]  # noqa: E731
    jobs = {
        "atoms": py("tools/validate_atoms.py"),
        "what everything rests on": py("tools/requires.py"),
        "drills": py("tools/drills.py"),
        "mistakes": py("tools/mistakes.py"),
        "form of readings": py("tools/form.py"),
        "pages": py("tools/pages.py"),
        "what a reader takes in hand": py("tools/hands.py"),
        "records of quality": py("tools/quality.py"),
        "levels": py("tools/levels.py"),
        "placement": py("tools/placement.py"),
        "frozen graph": py("tools/validate.py"),
        "anchor file": py("tools/gen_anchor_check.py", "--check"),
        "book indexes": py("tools/book_index.py", "--check"),
        "conflict markers and home paths": py("tools/check_tree.py", "--base", fork),
        "characters that nobody can see": py("tools/unseen.py"),
        "edits against earlier versions": py("tools/lint_atom_edits.py", "--base", fork),
    }
    with ThreadPoolExecutor(os.cpu_count() or 2) as pool:
        for name, result in zip(jobs, pool.map(run, jobs.values())):
            report.add(name, result)


def tests(report, fork, full):
    if full:
        command = [sys.executable, "tools/affected_tests.py", "--run", "tests/conftest.py"]
    else:
        command = [sys.executable, "tools/affected_tests.py", "--run", "--base", fork]
    report.add("Python tests", run(command))


def lean(report, fork, full):
    changed = set(changed_paths(fork))
    full = full or bool(changed & PINS)
    modules, declarations, broken = lean_scope(changed, earlier=lambda path: run(["git", "show", f"{fork}:{path}"])[1])
    report.add("Lean imports", (not broken, "\n".join(broken), 0))
    report.add("no gap in a changed Lean proof", (not (found := gaps(changed)), "\n".join(found), 0))
    if not full and not modules:
        print("     no Lean module is concerned")
        return
    if not (ROOT / "lean/.lake/packages/mathlib").exists():
        report.add("Lean", (False, "Lean is not ready here: run `bash tools/cloud_lean.sh` first.", 0))
        return
    environment = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:{os.environ['PATH']}")
    if full:
        modules = ["Arche"]
    print(f"     building {'all of Lean' if full else f'{len(modules)} modules'}", flush=True)
    if not report.add("Lean build", run(["lake", "build", *modules], ROOT / "lean", env=environment)):
        return
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "declarations.lean"

        def ask(some):
            if full:
                text = run([sys.executable, "tools/validate_atoms.py", "--lean-checks"])[1]
            else:
                text = "".join(f"import {name}\n" for name in some) + "".join(
                    f"#check {declaration}\n" for name in some for declaration in declarations.get(name, []))
            file.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT / "lean", env=environment,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

        start = time.time()
        parts = in_parts(ask, modules)
        good, output = not any(part.returncode for part in parts), "".join(part.stdout for part in parts)
        seconds = time.time() - start
        errors = [line.split("declarations.lean:")[-1] for line in output.splitlines() if "error" in line]
        report.add("Lean declarations that the library names", (good, "\n".join(errors) or output, seconds))
    own = [(name, d) for name in ({module(p) for p in changed if p.startswith("lean/Arche")} & set(declarations))
           for d in declarations[name]]
    if any(lean_outside.reached(ROOT / "lean", name) for name, _ in own):
        start = time.time()
        bad, notes = lean_outside.problems(ROOT / "lean", own)
        report.add("certificates on an outside library, by every kernel", (not bad, "\n".join(notes + bad), time.time() - start))


def web(report, fork, full):
    if not full and not any(path.startswith(("web/", "library/inquiries/", "tests/fixtures/form/")) for path in changed_paths(fork)):
        print("     nothing in web/ or library/inquiries/ has changed, and no example of the form of readings")
        return
    folder = ROOT / "web"
    if not (folder / "node_modules").exists() and not report.add("npm ci", run(["npm", "ci"], folder)):
        return
    for step in ("check:types", "check:inquiries", "test:unit", "build", "test:browser"):
        if not report.add(f"web {step}", run(["npm", "run", step], folder)) and step == "build":
            return
    server = subprocess.Popen(["npx", "next", "start", "-p", "3100"], cwd=folder, start_new_session=True,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        wait = "until curl -sf -o /dev/null http://localhost:3100/desk; do sleep 1; done"
        report.add("web pages", run(["bash", "-c", f"timeout 60 sh -c '{wait}' && "
                                     "npm run check:pages -- http://localhost:3100"], folder))
    finally:
        os.killpg(server.pid, 15)


def git(*words):
    return subprocess.run(["git", *words], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def with_line(body, line):
    """A pull request's description with this line in it, in place of an earlier one, above the signature."""
    kept = re.sub(rf"^{re.escape(MARK)}.*\n*", "", body or "", flags=re.M)
    before, sign, after = kept.partition("🤖 Generated with")
    return f"{before.rstrip()}\n\n{line}\n" + (f"\n{sign}{after}" if sign else "")


def record(report, parts, base, full):
    """One line in the description of the pull request whose newest commit this is."""
    if git("status", "--porcelain"):
        raise SystemExit("Not recorded: there are changes that are not committed.")
    commit = git("rev-parse", "HEAD")
    result = f"failed: {', '.join(report.failed)}" if report.failed else f"passed: {', '.join(parts)}"
    line = f"{MARK} `{commit[:9]}` against `{base}`{', everything' if full else ''}; {result}."

    def api(path, *words, **options):
        done = subprocess.run(["gh", "api", f"repos/{REPO}/{path}", *words], capture_output=True, text=True, **options)
        if done.returncode:
            raise SystemExit(f"Not recorded: {done.stderr.strip()}\nFor the pull request: {line}")
        return json.loads(done.stdout)
    found = [pull for pull in api("pulls?state=open&sort=updated&direction=desc&per_page=100")
             if pull["head"]["sha"] == commit]
    for pull in found:
        body = json.dumps({"body": with_line(pull["body"], line)})
        api(f"pulls/{pull['number']}", "-X", "PATCH", "--input", "-", input=body)
        print(f"recorded in pull request {pull['number']}")
    if not found:
        raise SystemExit(f"Not recorded: no open pull request ends with this commit.\nFor the pull request: {line}")


def inputs(base):
    """Committed inputs are identified by their trees. Flag any local differences separately."""
    return dict(head=git("rev-parse", "HEAD"), tree=git("rev-parse", "HEAD^{tree}"),
                base=git("rev-parse", "--verify", "--end-of-options", base + "^{commit}"),
                dirty=bool(git("status", "--porcelain")))


def evidence(report, before, args, fork, parts):
    after = inputs(args.base)
    versions = {}
    for package in ("pytest", "pytest-xdist", "jsonschema", "pyyaml"):
        try:
            versions[package] = metadata.version(package)
        except metadata.PackageNotFoundError:
            versions[package] = None
    folder = ROOT / "build/checks"
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=folder, prefix=before["head"][:12] + "-",
                                     suffix=".json", delete=False) as stream:
        result = dict(before=before, after=after, merge_base=fork, parts=parts,
                      command=["python3", "tools/check.py", *sys.argv[1:]], python=sys.version.split()[0],
                      packages=versions, steps=report.steps, passed=not report.failed,
                      artifact=str(Path(stream.name).relative_to(ROOT)))
        json.dump(result, stream, indent=2)
    print(f"Local check record: {result['artifact']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main", help="the branch that the change goes into")
    parser.add_argument("--only", action="append", choices=PARTS, help="run this part only; may be given twice")
    parser.add_argument("--full", action="store_true", help="all Python tests, all of Lean and the site")
    parser.add_argument("--record", action="store_true", help="write the result into the pull request")
    parser.add_argument("--evidence", action="store_true", help="write a local check record in build/checks")
    args = parser.parse_args()
    parts = [part for part in PARTS if part in (args.only or PARTS)]
    try:
        fork = git("merge-base", args.base, "HEAD")
    except subprocess.CalledProcessError as error:
        parser.error(error.stderr.strip())
    if args.evidence:
        before = inputs(args.base)
    report = Report()
    for part in parts:
        print(f"-- {part}", flush=True)
        globals()[part](report, fork, args.full)
    print(f"\n{len(report.passed)} passed, {len(report.failed)} failed"
          + (f": {', '.join(report.failed)}" if report.failed else ""))
    if args.evidence:
        evidence(report, before, args, fork, parts)
    if args.record:
        record(report, parts, args.base, args.full)
    raise SystemExit(1 if report.failed else 0)


if __name__ == "__main__":
    main()
