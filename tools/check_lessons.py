#!/usr/bin/env python3
"""The gate for test lessons: check lessons/ against lessons/FORMAT.md.

Usage:
  python3 tools/check_lessons.py                     # errors and warnings; exit 1 on errors
  python3 tools/check_lessons.py --run-checks        # also run every checks/*.py (clusters and techniques)
  python3 tools/check_lessons.py --cluster actions   # report on one cluster directory only
  python3 tools/check_lessons.py --report            # also print a table per cluster
  python3 tools/check_lessons.py --strict            # warnings count as errors
  python3 tools/check_lessons.py --no-math           # do not render formulas with KaTeX
  python3 tools/check_lessons.py --root /tmp/copy    # check <root>/lessons/ instead

Messages are printed as `path:line: [E] message` or `path:line: [W] message`, then
one summary line. Ids from the whole library are always loaded, so that uniqueness
and references are checked library-wide even when --cluster narrows the report.

Formulas are rendered by tools/lessons_katex/check.js (KaTeX, in one node process).
If its node_modules/ is missing the gate runs `npm install` there once; if node or
the install is unavailable it warns "mathematics not checked" and carries on.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

import yaml

REPO = Path(__file__).resolve().parent.parent
KATEX_DIR = Path(__file__).resolve().parent / "lessons_katex"

SECTIONS = [
    "Two cases first",
    "Statements",
    "Proofs",
    "Examples and false neighbours",
    "Exercises",
    "Techniques in this lesson",
    "Connections",
    "Check record",
]
KINDS = ["definition", "theorem", "proof", "example", "false-statement", "pair", "exercise"]
FORMS = ["compute", "true-false", "example-hunt", "order-lines", "find-flaw", "fill-step", "prove", "explore"]
MARKINGS = ["rule", "judged"]
LEVELS = ["1", "2", "3", "4"]
CHECK_STATES = ["none", "attacked", "script", "disputed"]
RELS = {"uses", "generalises", "specialises", "equivalent-to", "same-idea-as", "contrasts-with", "illuminates"}
ATTRS = {"kind", "id", "of", "form", "marking", "level", "check"}
FRONT_MATTER_KEYS = ["id", "title", "cluster", "state", "assumes", "techniques", "connections", "checks"]
PROPOSAL_KEYS = {"techniques", "cross_cluster_proofs", "cross_links", "disputed", "requests", "notes"}
ID_PREFIX = {"example": "eg-", "false-statement": "false-", "pair": "pair-"}

MIN_EXERCISES, MIN_FORMS, MIN_MIXED_SHEET = 12, 5, 20
SCRIPT_TIMEOUT = 180

PART = r"[a-z0-9]+(?:-[a-z0-9]+)*"
ID_RE = re.compile(rf"^{PART}(?:\.{PART})*$")
PART_RE = re.compile(rf"^{PART}$")
LESSON_FILE_RE = re.compile(rf"^(\d\d)-({PART})\.md$")
MARKER_RE = re.compile(r"^\s*<!--\s*unit:(.*?)-->\s*$")
HEADING2_RE = re.compile(r"^ {0,3}##(?:[ \t]+(.*?))?[ \t]*$")
FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
INLINE_CODE_RE = re.compile(r"(`+)(.+?)\1")
REF_RE = re.compile(r"\[\[([^\[\]\n]+?)\]\]")
BANNED_RE = re.compile(
    r"\b(clearly|obviously|trivially|it\s+is\s+easy\s+to\s+see|the\s+reader\s+may\s+check)\b", re.IGNORECASE)
SET_BRACE_RE = re.compile(r"(?<!\\)\\[{}]")
SUMMARY_RE = re.compile(r"<summary>\s*Solution\s*</summary>")


# ---------------------------------------------------------------------------
# Messages


@dataclass
class Message:
    path: str
    line: int | None
    level: str  # "E" or "W"
    text: str
    scopes: tuple  # cluster directories this message belongs to; () means always shown


class Log:
    def __init__(self):
        self.messages: list[Message] = []

    def err(self, path, line, text, *scopes):
        self.messages.append(Message(path, line, "E", text, scopes))

    def warn(self, path, line, text, *scopes):
        self.messages.append(Message(path, line, "W", text, scopes))

    def shown(self, cluster: str | None) -> list[Message]:
        keep = [m for m in self.messages if cluster is None or not m.scopes or cluster in m.scopes]
        return sorted(keep, key=lambda m: (m.path, m.line or 0))


def fmt(m: Message) -> str:
    where = m.path if m.line is None else f"{m.path}:{m.line}"
    return f"{where}: [{m.level}] {m.text}"


# ---------------------------------------------------------------------------
# Reading files


def load_yaml(path: Path, rel: str, log: Log, scope=()):
    """Parse a YAML file; log an error and return None if it does not parse."""
    try:
        return yaml.safe_load(path.read_text(encoding="utf-8"))
    except yaml.YAMLError as e:
        mark = getattr(e, "problem_mark", None)
        log.err(rel, mark.line + 1 if mark else 1, f"invalid YAML: {getattr(e, 'problem', e)}", *scope)
    except (OSError, UnicodeDecodeError) as e:
        log.err(rel, 1, f"cannot read: {e}", *scope)
    return None


def walk_strings(node, keys):
    """Every string value, at any depth, under a mapping key in `keys`."""
    if isinstance(node, dict):
        for k, v in node.items():
            if k in keys and isinstance(v, str):
                yield v
            yield from walk_strings(v, keys)
    elif isinstance(node, list):
        for x in node:
            yield from walk_strings(x, keys)


def walk_all_strings(node):
    """Every string at any depth: mapping values and list items."""
    if isinstance(node, dict):
        for v in node.values():
            yield from walk_all_strings(v)
    elif isinstance(node, list):
        for x in node:
            yield from walk_all_strings(x)
    elif isinstance(node, str):
        yield node


def walk_mappings(node):
    if isinstance(node, dict):
        yield node
        for v in node.values():
            yield from walk_mappings(v)
    elif isinstance(node, list):
        for x in node:
            yield from walk_mappings(x)


@dataclass
class Unit:
    kind: str
    id: str
    attrs: dict
    start: int  # index of the marker line
    end: int  # index one past the unit's last line
    section: str | None
    lesson: "Lesson"

    @property
    def line(self) -> int:
        return self.start + 1

    @property
    def checks(self) -> list[str]:
        return [c.strip() for c in self.attrs.get("check", "").split(",") if c.strip()]


@dataclass
class Lesson:
    path: Path
    rel: str
    scope: str  # cluster directory, or "techniques"
    slug: str
    technique: bool
    lines: list[str] = field(default_factory=list)
    fm: dict | None = None
    fm_end: int = 0  # index of the first body line
    fenced: list[bool] = field(default_factory=list)
    prose: list[str] = field(default_factory=list)  # lines with code and mathematics blanked
    maths: list[tuple[int, str, bool]] = field(default_factory=list)  # (line, tex, display)
    headings: list[tuple[int, str]] = field(default_factory=list)  # (index, text)
    units: list[Unit] = field(default_factory=list)

    def fm_line(self, needle) -> int:
        """The line of the front matter that mentions `needle`, else line 1."""
        needle = str(needle)
        for i in range(1, max(self.fm_end - 1, 1)):
            if needle in self.lines[i]:
                return i + 1
        return 1


def read_lesson(path: Path, rel: str, scope: str, slug: str, technique: bool, log: Log) -> Lesson:
    ls = Lesson(path, rel, scope, slug, technique)
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as e:
        log.err(rel, 1, f"cannot read: {e}", scope)
        return ls
    ls.lines = text.lstrip("﻿").split("\n")
    report = log if not technique else Log()  # technique lessons: front matter is not checked
    if ls.lines and ls.lines[0].strip() == "---":
        close = next((i for i in range(1, len(ls.lines)) if ls.lines[i].strip() in ("---", "...")), None)
        if close is None:
            report.err(rel, 1, "front matter is not closed by a line '---'", scope)
        else:
            ls.fm_end = close + 1
            try:
                fm = yaml.safe_load("\n".join(ls.lines[1:close]))
            except yaml.YAMLError as e:
                mark = getattr(e, "problem_mark", None)
                report.err(rel, mark.line + 2 if mark else 1,
                           f"front matter is not valid YAML: {getattr(e, 'problem', e)}", scope)
            else:
                if isinstance(fm, dict):
                    ls.fm = fm
                else:
                    report.err(rel, 1, "front matter must be a YAML mapping", scope)
    else:
        report.err(rel, 1, "no front matter: the file must start with a line '---'", scope)
    scan_body(ls, log)
    return ls


def scan_body(ls: Lesson, log: Log) -> None:
    """Find fenced code, mathematics, headings and unit markers in the body."""
    n = len(ls.lines)
    ls.fenced = [False] * n
    fence = None
    for i in range(ls.fm_end, n):
        m = FENCE_RE.match(ls.lines[i])
        if fence is None:
            if m:
                fence = m.group(1)
                ls.fenced[i] = True
        else:
            ls.fenced[i] = True
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence) \
                    and not ls.lines[i].strip()[len(m.group(1)):].strip():
                fence = None
    for i in range(ls.fm_end):
        ls.fenced[i] = True  # front matter is not body text

    # Blank fenced code and inline code, keeping every column where it was.
    text = []
    for i, line in enumerate(ls.lines):
        if ls.fenced[i]:
            text.append("")
        else:
            text.append(INLINE_CODE_RE.sub(lambda m: " " * len(m.group(0)), line))

    # Mathematics, paragraph by paragraph.
    ls.prose = list(text)
    i = ls.fm_end
    while i < n:
        if not text[i].strip():
            i += 1
            continue
        j = i
        while j < n and text[j].strip():
            j += 1
        para = "\n".join(text[i:j])
        spans, unbalanced = scan_math(para)
        chars = list(para)
        for start, end, tex, display in spans:
            line = i + para.count("\n", 0, start)
            ls.maths.append((line + 1, tex, display))
            for k in range(start, end):
                if chars[k] != "\n":
                    chars[k] = " "
        if unbalanced is not None:
            line = i + para.count("\n", 0, unbalanced)
            log.err(ls.rel, line + 1, "unbalanced $: a formula is opened and not closed in this paragraph",
                    ls.scope)
        ls.prose[i:j] = "".join(chars).split("\n")
        i = j

    # Headings and unit markers, outside fenced code.
    events = []
    for i in range(ls.fm_end, n):
        if ls.fenced[i]:
            continue
        line = ls.lines[i]
        h = HEADING2_RE.match(line)
        if h:
            ls.headings.append((i, (h.group(1) or "").strip()))
            events.append(i)
            continue
        m = MARKER_RE.match(line)
        if m:
            events.append(i)
        elif "<!-- unit:" in line or "<!--unit:" in line:
            if not ls.technique:
                log.err(ls.rel, i + 1, "malformed unit marker: it must be alone on its line, "
                        "as <!-- unit: key=value ... -->", ls.scope)
    events.append(n)
    section = None
    for a, b in zip(events, events[1:]):
        h = HEADING2_RE.match(ls.lines[a])
        if h:
            section = (h.group(1) or "").strip()
            continue
        attrs = parse_marker(ls, a, MARKER_RE.match(ls.lines[a]).group(1), log)
        ls.units.append(Unit(attrs.get("kind", ""), attrs.get("id", ""), attrs, a, b, section, ls))


def parse_marker(ls: Lesson, i: int, content: str, log: Log) -> dict:
    attrs = {}
    for tok in content.split():
        key, eq, value = tok.partition("=")
        if not eq or not key or not value:
            if not ls.technique:
                log.err(ls.rel, i + 1, f"unit marker: '{tok}' is not of the form key=value", ls.scope)
            continue
        if key in attrs and not ls.technique:
            log.err(ls.rel, i + 1, f"unit marker: attribute {key} is given twice", ls.scope)
        attrs[key] = value
    return attrs


def scan_math(text: str):
    """Spans (start, end, tex, display) of $...$ and $$...$$ in a paragraph, and the
    offset of an unclosed $ (or None). A backslash escapes the next character."""
    spans, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if c != "$":
            i += 1
            continue
        delim = "$$" if text.startswith("$$", i) else "$"
        j = i + len(delim)
        close = None
        while j < n:
            if text[j] == "\\":
                j += 2
                continue
            if text.startswith(delim, j):
                close = j
                break
            j += 1
        if close is None:
            return spans, i
        spans.append((i, close + len(delim), text[i + len(delim):close], delim == "$$"))
        i = close + len(delim)
    return spans, None


# ---------------------------------------------------------------------------
# The library


class Library:
    def __init__(self, root: Path, log: Log):
        self.root = root
        self.dir = root / "lessons"
        self.log = log
        self.clusters: dict[str, dict] = {}  # cluster id -> {"directory": ...}
        self.dir_to_cluster: dict[str, str] = {}
        self.known: set[str] = set()  # ids a reference may resolve to
        self.defined: dict[str, list[tuple[str, int, str]]] = defaultdict(list)  # id -> (rel, line, scope)
        self.lessons: list[Lesson] = []
        self.technique_lessons: list[Lesson] = []
        self.proposals: dict[str, object] = {}  # cluster directory -> parsed proposals.yaml

    def rel(self, path: Path) -> str:
        try:
            return path.relative_to(self.root).as_posix()
        except ValueError:
            return str(path)

    def load(self) -> None:
        self.load_clusters()
        self.load_blueprints()
        self.load_registry()
        groups = self.dir / "groups"
        dirs = sorted(p for p in groups.iterdir() if p.is_dir()) if groups.is_dir() else []
        for d in dirs:
            self.load_proposals(d)
            self.load_plan(d)
            for p in sorted(d.glob("*.md")):
                m = LESSON_FILE_RE.match(p.name)
                if m:
                    self.lessons.append(read_lesson(p, self.rel(p), d.name, m.group(2), False, self.log))
        tech = self.dir / "techniques"
        if tech.is_dir():
            for p in sorted(tech.glob("*.md")):
                if p.name != "README.md":
                    self.technique_lessons.append(read_lesson(p, self.rel(p), "techniques", p.stem, True, self.log))
        for ls in self.lessons:
            if ls.fm and isinstance(ls.fm.get("id"), str):
                self.defined[ls.fm["id"]].append((ls.rel, ls.fm_line("id:"), ls.scope))
            for u in ls.units:
                if u.id:
                    self.defined[u.id].append((ls.rel, u.line, ls.scope))
        self.known |= set(self.defined)
        for ls in self.technique_lessons:
            if ls.fm and isinstance(ls.fm.get("id"), str):
                self.known.add(ls.fm["id"])
            self.known |= {u.id for u in ls.units if u.id}

    def load_clusters(self) -> None:
        path = self.dir / "blueprint" / "clusters.yaml"
        if not path.is_file():
            return
        data = load_yaml(path, self.rel(path), self.log)
        if data is None:
            return
        self.known |= set(walk_strings(data, {"id"}))
        entries = data.get("clusters") if isinstance(data, dict) else None
        for c in entries if isinstance(entries, list) else []:
            if isinstance(c, dict) and isinstance(c.get("id"), str):
                directory = c.get("directory")
                self.clusters[c["id"]] = {"directory": directory if isinstance(directory, str) else None}
                if isinstance(directory, str):
                    self.dir_to_cluster[directory] = c["id"]

    def load_blueprints(self) -> None:
        bp = self.dir / "blueprint"
        if not bp.is_dir():
            return
        for path in sorted(bp.glob("*.yaml")):
            if path.name == "clusters.yaml":
                continue
            data = load_yaml(path, self.rel(path), self.log)
            cluster = path.stem
            self.known |= set(walk_strings(data, {"id", "of"}))
            for m in walk_mappings(data):
                route = m.get("route")
                for entry in route if isinstance(route, list) else []:
                    if isinstance(entry, dict) and isinstance(entry.get("slug"), str):
                        self.known.add(f"lesson.{cluster}.{entry['slug']}")
                of, slug = m.get("of"), m.get("slug")
                if isinstance(of, str) and isinstance(slug, str):
                    self.known.add(f"{of}.{slug}")
                    if not slug.startswith("proof-"):
                        self.known.add(f"{of}.proof-{slug}")

    def load_registry(self) -> None:
        path = self.dir / "techniques" / "registry.yaml"
        if path.is_file():
            self.known |= set(walk_strings(load_yaml(path, self.rel(path), self.log), {"id"}))

    def load_plan(self, d: Path) -> None:
        """A cluster whose plan is its own plan.yaml, not a blueprint file: its planned ids may be cited."""
        path = d / "plan.yaml"
        cluster = self.dir_to_cluster.get(d.name)
        if not path.is_file() or not cluster or (self.dir / "blueprint" / f"{cluster}.yaml").is_file():
            return
        data = load_yaml(path, self.rel(path), self.log, (d.name,))
        pattern = re.compile(rf"{re.escape(cluster)}\.[a-z0-9][a-z0-9-]*(\.[a-z0-9][a-z0-9-]*)?")
        self.known |= {s for s in walk_all_strings(data) if pattern.fullmatch(s)}

    def load_proposals(self, d: Path) -> None:
        path = d / "proposals.yaml"
        if not path.is_file():
            return
        rel = self.rel(path)
        data = load_yaml(path, rel, self.log, (d.name,))
        if data is None:
            return
        self.proposals[d.name] = data
        if not isinstance(data, dict):
            self.log.err(rel, 1, "proposals.yaml must be a YAML mapping", d.name)
            return
        for key in data:
            if key not in PROPOSAL_KEYS:
                self.log.err(rel, 1, f"proposals.yaml: unknown top-level key {key!r}; allowed: "
                             + ", ".join(sorted(PROPOSAL_KEYS)), d.name)
        self.known |= set(walk_strings(data.get("techniques"), {"id"}))


# ---------------------------------------------------------------------------
# Checks on one lesson


def nonempty_str(x) -> bool:
    return isinstance(x, str) and bool(x.strip())


def check_front_matter(lib: Library, ls: Lesson) -> None:
    fm, err = ls.fm, lambda line, text: lib.log.err(ls.rel, line, text, ls.scope)
    if fm is None:
        return
    for key in FRONT_MATTER_KEYS:
        if key not in fm:
            err(1, f"front matter: missing key {key}")
    for key in ("id", "title", "cluster"):
        if key in fm and not nonempty_str(fm[key]):
            err(ls.fm_line(f"{key}:"), f"front matter: {key} must be a non-empty string")
    if "state" in fm and fm["state"] != "draft":
        err(ls.fm_line("state:"), f"front matter: state must be draft, not {fm['state']!r}")

    assumes = fm.get("assumes")
    if "assumes" in fm and not isinstance(assumes, list):
        err(ls.fm_line("assumes:"), "front matter: assumes must be a list")
    for a in assumes if isinstance(assumes, list) else []:
        if not isinstance(a, dict) or not nonempty_str(a.get("id")) or not nonempty_str(a.get("reason")):
            err(ls.fm_line("assumes:"), f"front matter: each assumes entry needs a non-empty id and reason: {a!r}")

    techniques = fm.get("techniques")
    if "techniques" in fm and not isinstance(techniques, list):
        err(ls.fm_line("techniques:"), "front matter: techniques must be a list")
    for t in techniques if isinstance(techniques, list) else []:
        if not isinstance(t, str) or not t.startswith("tech."):
            err(ls.fm_line("techniques:"), f"front matter: technique {t!r} must be an id starting tech.")

    connections = fm.get("connections")
    if "connections" in fm and not isinstance(connections, list):
        err(ls.fm_line("connections:"), "front matter: connections must be a list")
    for c in connections if isinstance(connections, list) else []:
        if not isinstance(c, dict) or not all(nonempty_str(c.get(k)) for k in ("from", "rel", "to", "reason")):
            err(ls.fm_line("connections:"), f"front matter: each connection needs from, rel, to and reason: {c!r}")
        elif c["rel"] not in RELS:
            err(ls.fm_line(c["rel"]), f"front matter: connection rel {c['rel']!r} must be one of "
                + ", ".join(sorted(RELS)))

    checks = fm.get("checks")
    if checks is not None and not isinstance(checks, dict):
        err(ls.fm_line("checks:"), "front matter: checks must be a mapping")
    scripts = checks.get("scripts") if isinstance(checks, dict) else None
    if isinstance(scripts, str):
        scripts = [scripts]
    if scripts is not None and not isinstance(scripts, list):
        err(ls.fm_line("scripts"), "front matter: checks.scripts must be a list of paths")
    for s in scripts if isinstance(scripts, list) else []:
        if not isinstance(s, str) or not (ls.path.parent / s).is_file():
            err(ls.fm_line(s), f"front matter: check script {s} does not exist "
                f"(paths are relative to {ls.path.parent.name}/)")

    # The id and the place of the file.
    cluster, lid = fm.get("cluster"), fm.get("id")
    if nonempty_str(cluster):
        expected = f"lesson.{cluster}.{ls.slug}"
        if isinstance(lid, str) and lid != expected:
            err(ls.fm_line("id:"), f"lesson id must be {expected} (cluster and file name), not {lid}")
        if lib.clusters:
            if cluster not in lib.clusters:
                err(ls.fm_line("cluster:"), f"cluster {cluster} is not in lessons/blueprint/clusters.yaml")
            else:
                directory = lib.clusters[cluster]["directory"]
                if directory and directory != ls.path.parent.name:
                    err(ls.fm_line("cluster:"), f"a lesson of {cluster} must be in lessons/groups/{directory}/")


def check_sections(lib: Library, ls: Lesson) -> None:
    err = lambda line, text: lib.log.err(ls.rel, line, text, ls.scope)
    found = []  # (index, title) of the first occurrence of each expected section
    for i, title in ls.headings:
        if title not in SECTIONS:
            err(i + 1, f"unexpected section '## {title}'; the sections are: " + "; ".join(SECTIONS))
        elif title in (t for _, t in found):
            err(i + 1, f"section '## {title}' appears twice")
        else:
            found.append((i, title))
    titles = [t for _, t in found]
    for title in SECTIONS:
        if title not in titles:
            err(1, f"missing section '## {title}'")
    expected = sorted(titles, key=SECTIONS.index)
    if titles != expected:
        k = next(k for k, (got, want) in enumerate(zip(titles, expected)) if got != want)
        err(found[k][0] + 1, "sections are out of order; the order is: " + "; ".join(SECTIONS))


def check_unit(lib: Library, u: Unit) -> None:
    ls, a = u.lesson, u.attrs
    err = lambda text: lib.log.err(ls.rel, u.line, text, ls.scope)
    for key in a:
        if key not in ATTRS:
            err(f"unit marker: unknown attribute {key}")
    if "kind" not in a:
        err("unit marker: missing kind")
    elif u.kind not in KINDS:
        err(f"unit marker: unknown kind {u.kind!r}; kinds are " + ", ".join(KINDS))
    if "id" not in a:
        err("unit marker: missing id")
    elif not ID_RE.match(u.id):
        err(f"unit id {u.id!r} is not lower-case parts separated by dots, hyphens inside a part")
    if "check" not in a:
        err("unit marker: missing check (one or more of " + ", ".join(CHECK_STATES) + ")")
    else:
        bad = [c for c in a["check"].split(",") if c not in CHECK_STATES]
        if bad:
            err(f"unit marker: bad check value {','.join(bad)!r}; allowed: " + ", ".join(CHECK_STATES))
    last = u.id.rsplit(".", 1)[-1]
    if u.kind == "proof":
        of = a.get("of")
        if not of:
            err("a proof needs of=<statement id>")
        elif not ID_RE.match(of):
            err(f"of={of!r} is not a valid id")
        elif u.id and not (u.id.startswith(of + ".proof-") and PART_RE.match(u.id[len(of) + 1:])):
            err(f"proof id must be {of}.proof-<slug>, not {u.id}")
    elif u.kind == "exercise":
        if u.id and not u.id.startswith("x."):
            err(f"exercise id must start x., not {u.id}")
        for key, allowed in (("form", FORMS), ("marking", MARKINGS), ("level", LEVELS)):
            if key not in a:
                err(f"an exercise needs {key}= (one of " + ", ".join(allowed) + ")")
            elif a[key] not in allowed:
                err(f"exercise {key} {a[key]!r} must be one of " + ", ".join(allowed))
    elif u.kind in ID_PREFIX and u.id and not last.startswith(ID_PREFIX[u.kind]):
        err(f"the last part of the id of a {u.kind} unit must start {ID_PREFIX[u.kind]}, not {u.id}")


def check_solution(lib: Library, u: Unit) -> int:
    """Check an exercise's solution block; return the index where its statement ends."""
    ls = u.lesson
    err = lambda line, text: lib.log.err(ls.rel, line, text, ls.scope)
    body = [i for i in range(u.start + 1, u.end) if not ls.fenced[i]]
    s = next((i for i in body if SUMMARY_RE.search(ls.lines[i])), None)
    if s is None:
        err(u.line, f"exercise {u.id} has no solution: <details> with <summary>Solution</summary>")
        return u.end
    if "<details" in ls.lines[s][:SUMMARY_RE.search(ls.lines[s]).start()]:
        d = s
    else:
        d = next((i for i in range(s - 1, u.start, -1) if ls.lines[i].strip()), None)
        if d is None or "<details" not in ls.lines[d]:
            err(s + 1, f"exercise {u.id}: <summary>Solution</summary> must come right after <details>")
            d = s
    if s + 1 >= u.end or ls.lines[s + 1].strip():
        err(s + 1, f"exercise {u.id}: leave a blank line after the <summary> line")
    depth, close = 1, None
    for i in range(s + 1, u.end):
        if ls.fenced[i]:
            continue
        depth += ls.lines[i].count("<details") - ls.lines[i].count("</details>")
        if depth <= 0:
            close = i
            break
    if close is None:
        err(s + 1, f"exercise {u.id}: the solution's <details> is not closed before the next unit")
        close = u.end
    elif not ls.lines[close].strip().startswith("</details>") or not ls.lines[close - 1].strip() == "":
        err(close + 1, f"exercise {u.id}: put </details> on its own line, after a blank line")
    inside = "\n".join(ls.lines[s + 1:close])
    for label in ("**Techniques.**", "**Where else.**"):
        if label not in inside:
            err(s + 1, f"exercise {u.id}: the solution needs {label} inside <details>")
    return d


def refs_in(ls: Lesson, start: int, end: int):
    for i in range(start, end):
        for m in REF_RE.finditer(ls.prose[i]):
            yield i + 1, m.group(1).strip()


def check_references(lib: Library, ls: Lesson) -> None:
    err = lambda line, text: lib.log.err(ls.rel, line, text, ls.scope)
    for line, ref in refs_in(ls, ls.fm_end, len(ls.lines)):
        if ref not in lib.known:
            err(line, f"unresolved reference [[{ref}]]")
    fm = ls.fm or {}
    ids = []
    if not ls.technique:
        ids += [("assumes", a.get("id")) for a in fm.get("assumes") or [] if isinstance(a, dict)]
        for c in fm.get("connections") or []:
            if isinstance(c, dict):
                ids += [("connections", c.get("from")), ("connections", c.get("to"))]
        ids += [("techniques", t) for t in fm.get("techniques") or []] if isinstance(fm.get("techniques"), list) else []
    for where, x in ids:
        if nonempty_str(x) and x not in lib.known:
            err(ls.fm_line(x), f"front matter {where}: unresolved id {x}")
    for u in ls.units:
        of = u.attrs.get("of")
        if u.kind == "proof" and of and ID_RE.match(of) and of not in lib.known:
            err(u.line, f"proof of unresolved statement {of}")


def check_prose(lib: Library, ls: Lesson) -> None:
    for i in range(ls.fm_end, len(ls.lines)):
        if MARKER_RE.match(ls.lines[i]):
            continue
        for m in BANNED_RE.finditer(ls.prose[i]):
            lib.log.warn(ls.rel, i + 1, f"'{m.group(0)}': give the reason instead (FORMAT.md section 9)", ls.scope)
    for line, tex, display in ls.maths:
        if SET_BRACE_RE.search(tex):
            lib.log.warn(ls.rel, line, "write \\lbrace and \\rbrace, not \\{ and \\}, in mathematics", ls.scope)
        if "|" in tex and ls.lines[line - 1].lstrip().startswith("|"):
            lib.log.warn(ls.rel, line, "a | inside mathematics on a table row breaks the table on GitHub", ls.scope)


def check_lesson_units(lib: Library, ls: Lesson) -> None:
    warn = lambda line, text: lib.log.warn(ls.rel, line, text, ls.scope)
    exercises = [u for u in ls.units if u.kind == "exercise"]
    for u in ls.units:
        check_unit(lib, u)
        if "disputed" in u.checks and not any(
                ls.lines[i].lstrip().startswith("> **Disputed.**") for i in range(u.start + 1, u.end)):
            warn(u.line, f"{u.id} is marked disputed but has no line '> **Disputed.** ...'")
    for u in exercises:
        statement_end = check_solution(lib, u)
        for line, ref in refs_in(ls, u.start + 1, statement_end):
            if ref.startswith("tech."):
                warn(line, f"exercise {u.id} names the technique [[{ref}]] before its solution")
    n = len(exercises)
    if ls.slug == "mixed-sheet":
        if n < MIN_MIXED_SHEET:
            warn(1, f"a mixed sheet needs at least {MIN_MIXED_SHEET} exercises; this has {n}")
    else:
        forms = {u.attrs.get("form") for u in exercises} & set(FORMS)
        levels = {u.attrs.get("level") for u in exercises}
        if n < MIN_EXERCISES:
            warn(1, f"at least {MIN_EXERCISES} exercises are expected; this lesson has {n}")
        if len(forms) < MIN_FORMS:
            warn(1, f"exercises should use at least {MIN_FORMS} forms; this lesson uses {len(forms)}")
        missing = [lv for lv in ("1", "2", "3") if lv not in levels]
        if missing:
            warn(1, "no exercise at level " + ", ".join(missing))
    if not any(u.kind == "pair" and u.section == SECTIONS[0] for u in ls.units):
        line = next((i + 1 for i, t in ls.headings if t == SECTIONS[0]), 1)
        warn(line, f"no pair unit under '## {SECTIONS[0]}'")


def check_library(lib: Library) -> None:
    log = lib.log
    for ident, places in lib.defined.items():
        first = places[0]
        for rel, line, scope in places[1:]:
            log.err(rel, line, f"duplicate id {ident} (also at {first[0]}:{first[1]})", scope, first[2])
    for ls in lib.lessons:
        check_front_matter(lib, ls)
        check_sections(lib, ls)
        check_lesson_units(lib, ls)
        check_references(lib, ls)
        check_prose(lib, ls)
    for ls in lib.technique_lessons:
        check_references(lib, ls)
    proved = {u.attrs.get("of") for ls in lib.lessons + lib.technique_lessons for u in ls.units if u.kind == "proof"}
    for ls in lib.lessons:
        for u in ls.units:
            if u.kind == "theorem" and u.id and u.id not in proved:
                log.warn(ls.rel, u.line, f"theorem {u.id} has no proof unit anywhere in the library", ls.scope)


# ---------------------------------------------------------------------------
# Mathematics and check scripts


def check_maths(lib: Library, lessons: list[Lesson]) -> int:
    """Render every formula with KaTeX; return how many were rendered."""
    items, where = [], {}
    for ls in lessons:
        for line, tex, display in ls.maths:
            key = f"{len(items)}"
            items.append({"id": key, "tex": tex.strip(), "display": display})
            where[key] = (ls, line)
    if not items:
        return 0

    def not_checked(reason):
        lib.log.warn("lessons", None, f"mathematics not checked: {reason}")
        return 0

    node = shutil.which("node")
    if node is None:
        return not_checked("node is not installed")
    if not (KATEX_DIR / "node_modules" / "katex").is_dir():
        npm = shutil.which("npm")
        if npm is None:
            return not_checked("npm is not installed")
        try:
            p = subprocess.run([npm, "install", "--silent"], cwd=KATEX_DIR, capture_output=True, text=True,
                               timeout=300)
        except subprocess.TimeoutExpired:
            return not_checked("npm install timed out")
        if p.returncode != 0:
            return not_checked(f"npm install failed in {KATEX_DIR}: {(p.stderr or p.stdout).strip()[-300:]}")
    try:
        p = subprocess.run([node, str(KATEX_DIR / "check.js")], input=json.dumps(items), capture_output=True,
                           text=True, timeout=300)
        results = json.loads(p.stdout)
    except subprocess.TimeoutExpired:
        return not_checked("KaTeX timed out")
    except json.JSONDecodeError:
        return not_checked(f"KaTeX did not run: {p.stderr.strip()[-300:]}")
    for r in results:
        if r.get("error"):
            ls, line = where[r["id"]]
            lib.log.err(ls.rel, line, f"KaTeX: {r['error']}", ls.scope)
    return len(items)


def run_check_scripts(lib: Library, dirs: list[str], run_techniques: bool = False) -> int:
    ran = 0
    places = [(name, lib.dir / "groups" / name) for name in dirs]
    if run_techniques:
        places.append(("techniques", lib.dir / "techniques"))
    for name, d in places:
        for script in sorted(d.glob("checks/*.py")):
            ran += 1
            rel = lib.rel(script)
            try:
                p = subprocess.run([sys.executable, script.relative_to(d).as_posix()], cwd=d, capture_output=True,
                                   text=True, timeout=SCRIPT_TIMEOUT)
            except subprocess.TimeoutExpired as e:
                out = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
                problem, output = f"timed out after {SCRIPT_TIMEOUT} s", out
            else:
                if p.returncode == 0:
                    continue
                problem, output = f"failed with exit code {p.returncode}", p.stdout + p.stderr
            tail = "\n".join("    " + ln for ln in output.rstrip().splitlines()[-15:])
            lib.log.err(rel, None, f"check script {problem}" + (f"; last lines of output:\n{tail}" if tail else ""),
                        name)
    return ran


# ---------------------------------------------------------------------------
# Output


def report(lib: Library, lessons: list[Lesson]) -> list[str]:
    by_cluster = defaultdict(list)
    for ls in lessons:
        by_cluster[ls.scope].append(ls)
    kinds_short = ["def", "thm", "proof", "eg", "false", "pair", "ex"]
    head = f"{'cluster':<16}{'lessons':>8}" + "".join(f"{k:>7}" for k in kinds_short) \
        + "".join(f"{c:>9}" for c in CHECK_STATES)
    out = ["", "Units by kind and check state", head]
    for name in sorted(by_cluster):
        units = [u for ls in by_cluster[name] for u in ls.units]
        kinds = Counter(u.kind for u in units)
        states = Counter(c for u in units for c in u.checks)
        out.append(f"{name:<16}{len(by_cluster[name]):>8}" + "".join(f"{kinds[k]:>7}" for k in KINDS)
                   + "".join(f"{states[c]:>9}" for c in CHECK_STATES))
    forms_short = ["comp", "t-f", "hunt", "order", "flaw", "fill", "prove", "expl"]
    out += ["", "Exercises by form and marking",
            f"{'cluster':<16}" + "".join(f"{f:>7}" for f in forms_short) + "".join(f"{m:>8}" for m in MARKINGS)]
    for name in sorted(by_cluster):
        ex = [u for ls in by_cluster[name] for u in ls.units if u.kind == "exercise"]
        forms = Counter(u.attrs.get("form") for u in ex)
        marks = Counter(u.attrs.get("marking") for u in ex)
        out.append(f"{name:<16}" + "".join(f"{forms[f]:>7}" for f in FORMS) + "".join(f"{marks[m]:>8}" for m in MARKINGS))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Check lessons/ against lessons/FORMAT.md.")
    ap.add_argument("--root", type=Path, default=REPO, help="directory holding lessons/ (default: the repo root)")
    ap.add_argument("--cluster", metavar="DIRNAME", help="report only on lessons/groups/DIRNAME/")
    ap.add_argument("--run-checks", action="store_true", help="run every checks/*.py script")
    ap.add_argument("--strict", action="store_true", help="count warnings as errors")
    ap.add_argument("--no-math", action="store_true", help="do not render formulas with KaTeX")
    ap.add_argument("--report", action="store_true", help="print a table per cluster")
    args = ap.parse_args(argv)

    log = Log()
    lib = Library(args.root.resolve(), log)
    lib.load()
    check_library(lib)

    cluster = args.cluster
    groups = lib.dir / "groups"
    if cluster is None:
        lessons = lib.lessons
        tech_lessons = lib.technique_lessons
        dirs = sorted(p.name for p in groups.iterdir() if p.is_dir()) if groups.is_dir() else []
    else:
        if not (groups / cluster).is_dir() and cluster not in lib.dir_to_cluster:
            log.err("lessons/groups", None, f"no cluster directory {cluster}")
        lessons = [ls for ls in lib.lessons if ls.scope == cluster]
        tech_lessons = []
        dirs = [cluster] if (groups / cluster).is_dir() else []

    formulas = 0 if args.no_math else check_maths(lib, lessons + tech_lessons)
    scripts = run_check_scripts(lib, dirs, run_techniques=not args.cluster) if args.run_checks else 0

    shown = log.shown(cluster)
    for m in shown:
        print(fmt(m))
    errors = sum(m.level == "E" for m in shown)
    warnings = len(shown) - errors

    kinds = Counter(u.kind for ls in lessons for u in ls.units)
    units = ", ".join(f"{kinds[k]} {k}" for k in KINDS if kinds[k]) or "none"
    parts = [f"{len(lessons)} lessons" + (f" and {len(tech_lessons)} technique lessons" if tech_lessons else ""),
             f"units: {units}", f"{kinds['exercise']} exercises"]
    parts.append("mathematics skipped" if args.no_math else f"{formulas} formulas rendered")
    if args.run_checks:
        parts.append(f"{scripts} check scripts run")
    parts.append(f"{errors} errors, {warnings} warnings")
    if shown:
        print()
    print("; ".join(parts))
    if args.report:
        print("\n".join(report(lib, lessons)))
    return 1 if errors or (args.strict and warnings) else 0


if __name__ == "__main__":
    sys.exit(main())
