"""Build the file inventory of one reading with drills or one complete inquiry.

Controller fingerprints cover precisely Tree.parts. The packet also includes
the chapter's other files and the evidence below, all read as inert Git data.
"""
import copy
import functools
import json
import posixpath
import re
import subprocess
from pathlib import PurePosixPath

import yaml

import astra
import astra_work as work


def pin(text):
    if not isinstance(text, str) or not re.fullmatch("[0-9a-f]{40}", text):
        raise ValueError("use a full commit ID")
    return text


def safe(path):
    if (not isinstance(path, str) or not PurePosixPath(path).parts or path.startswith("/")
            or PurePosixPath(path).as_posix() != path or "\\" in path
            or any(p.lower() in ("..", ".git") for p in path.split("/"))
            or not path.isprintable()):
        raise ValueError("unsafe source path")
    return path


@functools.lru_cache(maxsize=3)
def _source(root, sha):
    """Key caches by the repository as well as the object ID."""
    tree = astra.Tree(sha)
    if tree.sha != sha:
        raise ValueError("source is not the pinned commit")
    tree.evidence = _evidence(root, astra.git("ls-tree", sha, "--", "library/atoms").split()[2]) if tree.atoms else {}
    tree.files.update(_files(sha, ["web/components", "web/lib", "web/inquiry"], recursive=True))
    return tree


@functools.lru_cache(maxsize=2)
def _evidence(root, oid):
    """Proof IDs often differ from their targets. Most sibling commits share this subtree."""
    run = subprocess.run(["git", "-C", str(root), "grep", "-Iz", "--no-textconv", "-E",
                          "^(proves|solves|refutes):", pin(oid)], capture_output=True, text=True)
    if run.returncode not in (0, 1) or run.stderr:
        raise ValueError("could not index the pinned atom evidence")
    evidence = {}
    for line in run.stdout.splitlines():
        file, _, field = line.partition("\0")
        if target := work.target_of(field):
            evidence.setdefault(target, []).append("library/atoms/" + file.split(":", 1)[1])
    return evidence


def _files(sha, paths, recursive=False):
    mode_flag = "-rz" if recursive else "-z"
    for line in astra.git("ls-tree", mode_flag, sha, "--", *paths).split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            mode, kind, oid = meta.split()
            if mode in ("100644", "100755") and kind == "blob":
                yield path, oid


def _text(tree, path):
    text = tree.read(path)  # reuse the controller's single git cat-file --batch pipe
    if text is None:
        raise ValueError(f"unavailable blob: {path}")
    return text


def _yaml(tree, path):
    return yaml.load(_text(tree, path), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))


def _premises(tree, path):
    """Use current edges. Older names in cited_uses survive splits and renames."""
    atom = _yaml(tree, path)
    for field, attr in (("requires", "atom"), ("techniques", "atom"), ("relations", "target")):
        for link in atom.get(field, []):
            yield tree.atoms.get(link[attr], "atom:" + link[attr])
    for key in atom.get("references", []):
        if key in tree.atoms:
            yield tree.atoms[key]
        elif key.startswith("lesson."):
            index = "library/migration/target-status.json"
            record = json.loads(_text(tree, index))[key]
            doc = safe("library/" + record["document"])
            if record["state"] != "source-document" or json.loads(_text(tree, doc))["frontmatter"]["id"] != key:
                raise ValueError(f"inconsistent source document {key}")
            yield doc
        else:
            doc = atom.get("source", {}).get("path", "")
            if not doc.startswith("library/sources/") or key not in json.loads(_text(tree, doc))["occurrences"]:
                raise ValueError(f"unresolved reference {key} in {path}")
            yield doc


def _drill_links(tree, data):
    """Entries may point to a check, a generated family or a drill in another file."""
    for pile in data["piles"]:
        for item in pile["items"]:
            if "check" in item:
                owner, name = item["check"].rsplit(".", 1)
                yield f"library/developments/{owner}/checks/{name}.yaml"
            if "family" in item:
                yield f"library/drills/families/{item['family']}.yaml"
                yield f"library/drills/banks/{item['family']}.json"
            if "use" in item:
                key = item["use"]
                path = safe(f"library/drills/{key.split('/')[0]}.yaml")
                if key not in {d.get("id") for p in _yaml(tree, path)["piles"] for d in p["items"]}:
                    raise ValueError(f"missing drill {key}")
                yield path


def _support(tree, paths, name, missing):
    """One hop of title links and atom prerequisites, recursive local code imports."""
    found = set(paths)
    reading = f"library/developments/{name}"

    def include(path):
        if safe(path) in tree.files:
            found.add(path)
        else:
            missing.add(path)

    def text(files, suffixes=(".md", ".yaml", ".yml")):
        return "\n".join(_text(tree, p) for p in sorted(files) if p.endswith(suffixes))

    body = text(paths)
    for path in paths:
        if path.endswith(".md"):
            for rel in re.findall(r"!\[[^\]]*\]\(([^/: )][^: )]*)\)", text([path])):
                include(posixpath.normpath(posixpath.join(posixpath.dirname(path), rel)))
    for key in re.findall(r"^:::?live[ \t]+([\w./-]+)", body, re.M):
        if "/" in key:
            include(f"web/components/study/hands/{safe(key)}.tsx")
        else:
            registry = "web/components/study/objects.tsx"
            include(registry)
            if registry in found and not re.search(rf"^\s*{re.escape(key)}:\s*\{{", _text(tree, registry), re.M):
                missing.add("live:" + key)
    for key in re.findall(r"^::check[ \t]+([\w.-]+)", body, re.M):
        include(f"{reading}/checks/{key}.yaml")
    for key in re.findall(r"^::proofs[ \t]+([\w.-]+)", body, re.M):
        include(f"{reading}/figures/{key}.yaml")
    for key in re.findall(r"^::bench[ \t]+([\w.-]+)", body, re.M):
        include(f"library/pages/{key}.bench.yaml")
    if re.search(r"^::worlds\b", body, re.M):
        include(f"{reading}/worlds.yaml")
    body = text(found)
    figures = re.findall(r"!\[([\w.-]+)\](?!\()", body)
    for key in figures + re.findall(r"^:::figure[ \t]+([\w.-]+)", body, re.M):
        local = f"{reading}/figures/{key}.svg"
        include(local if local in tree.files else f"library/drills/figures/{key}.svg")
    # Interactive text may cite atoms. TypeScript's value![0] is not a figure.
    code = text(found, (".js", ".mjs", ".ts", ".tsx"))
    body += "\n" + code
    for key in re.findall(r"(?:/read/|\(R:|^:::read[ \t]+R:)([\w.-]+)", body, re.M):
        base = f"library/developments/{key}"
        include(base + ".md")
        if base + "/mathematics.yaml" in tree.files:
            include(base + "/mathematics.yaml")
    for key in re.findall(r"(?:/inquiry/|\(Q:)([\w-]+)", body):
        include(f"library/inquiries/{key}/text.md")
    for key in re.findall(r"""^mathematics:\s*['"]?([\w./-]+\.yaml)""", text(found, (".md",)), re.M):
        include(key if key.startswith("library/") else "library/developments/" + key)

    # Follow the cited atoms and their proofs/solutions, then the named premises
    # of those atoms. Do not follow relations through the entire catalogue.
    explicit = (r"(?:\[\[(?=[\w-]+\.[\w.-]+(?:\]\]|[|#]))|/atom/|\(A:|^:::?(?:atom|bench|problem)\s+"
                r"""|^\s*(?:-\s*)?(?:atom|target):\s*['"]?)([\w.-]+)""")
    atoms = set(re.findall(explicit, body, re.M))
    atoms.update(tree.atoms.keys() & set(re.findall(r"[A-Za-z][\w-]*(?:\.[\w-]+)+", body)))
    problems = set(re.findall(r"^::problem\s+([\w.-]+)", body, re.M))
    for key in atoms:
        if key not in tree.atoms:
            missing.add("atom:" + key)
            continue
        evidence = tree.evidence.get(key, [])
        if key in problems and not any(work.field("solves", _text(tree, path)) == key for path in evidence):
            missing.add("solution:" + key)
        for path in [tree.atoms[key], *evidence]:
            include(path)
            for other in _premises(tree, path):
                include(other)
    for path in re.findall(r"(?:lean/Arche/[\w./-]+\.lean|library/evidence/[\w./-]+\.\w+)", text(found) + "\n" + code):
        include(path)

    _imports(tree, found, include)
    return found


def _imports(tree, found, include):
    """Follow local modules once, including re-exports and side-effect imports."""
    todo = list(found)
    while todo:
        path = todo.pop()
        if path.endswith(".lean"):
            deps = ["lean/" + m.replace(".", "/") + ".lean" for m in re.findall(
                r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Arche\.[\w.]+)", _text(tree, path), re.M)]
        elif path.endswith((".js", ".mjs", ".ts", ".tsx")):
            deps = []
            for rel in re.findall(r"""\b(?:from|import|require)\s*\(?\s*["'](\.[^"']+)["']""",
                                  _text(tree, path)):
                stem = posixpath.normpath(posixpath.join(posixpath.dirname(path), rel))
                deps.append(next((stem + s for s in ("", ".ts", ".tsx", ".js", "/index.ts", "/index.tsx")
                                  if stem + s in tree.files), stem))
        else:
            continue
        for dep in deps:
            if dep not in found:
                include(dep)
                if dep in found:
                    todo.append(dep)


def packet(row, default):
    """Resolve a validated row. Report unresolved links separately from open claims."""
    try:
        return _packet(row, default)
    except SystemExit as exc:  # astra.git reports an unavailable object by exiting
        raise ValueError(str(exc)) from exc
    except (KeyError, TypeError, AttributeError, yaml.YAMLError) as exc:
        raise ValueError(f"invalid supporting record: {exc}") from exc


def _packet(row, default):
    unit = row["unit"]
    kind, name = unit.split(":", 1)
    tree = _source(astra.ROOT, pin(row.get("source", default)))
    if kind not in ("reading", "inquiry") or name == "README":
        raise ValueError(f"{unit}: title absent")
    views = {unit: tree}
    assigned, refs, missing = {}, {}, set()

    def gather(source, own, extra=()):
        for path in own:
            assigned[safe(path)] = source.files[path]
        absent = {safe(p) for p in extra} - source.files.keys()
        if absent:
            source = copy.copy(source)
            source.files = source.files | dict(_files(source.sha, sorted(absent)))
        for path in absent:
            if path not in source.files:
                raise ValueError(f"missing explicit dependency {path}")
        for path in _support(source, set(own).union(extra), name, missing):
            oid = source.files[safe(path)]
            if refs.setdefault(path, oid) != oid:
                raise ValueError(f"conflicting dependency {path}")

    assignment_sha = None
    if kind == "inquiry":
        other = _source(astra.ROOT, pin(row.get("assignment_sha", tree.sha)))
        base = f"library/inquiries/{name}"
        if base + ".yaml" not in other.files:
            raise ValueError(f"missing end assignment {base}.yaml at {other.sha}")
        views[unit] = work.with_assignment(tree, unit, other)
        assignment_sha = other.sha
        entries = _yaml(other, base + ".yaml")
        if (not isinstance(entries, list) or not 2 <= len(entries) <= 3
                or not all(isinstance(e, dict) and isinstance(e.get("good"), list)
                           and all(e.get(k) for k in ("id", "title", "question", "good")) for e in entries)
                or len({e["id"] for e in entries}) != len(entries)):
            raise ValueError(f"incomplete end assignment {base}.yaml")
        gather(other, [base + ".yaml"])
        own = {p for p in tree.files if p.startswith(base + "/")}
        missing.update({f"{base}/{p}" for p in ("pieces.js", "math.js", "style.css", "notes.md",
                                                "check.mjs", "mathematics.yaml")} - own)
        pieces = base + "/pieces.js"
        if pieces in own:
            for key in re.findall(r"^:::piece[ \t]+([\w-]+)", _text(tree, base + "/text.md"), re.M):
                if not re.search(rf"""(?:^|[{{,])\s*['"]?{re.escape(key)}['"]?\s*[(,:]""", _text(tree, pieces), re.M):
                    missing.add(f"{pieces}#{key}")
    else:
        base = f"library/developments/{name}"
        reading = base + ".md"
        if reading not in tree.files:
            raise ValueError(f"missing reading {reading}")
        own = tree.parts(unit)
        body = _text(tree, reading)
        if re.search(r"^raised:", body, re.M) and base + "/again.yaml" not in tree.files:
            missing.add(base + "/again.yaml")
        drills = "drills:" + name
        other = _source(astra.ROOT, pin(row.get("drills_sha", tree.sha)))
        path = f"library/drills/{name}.yaml"
        if path in other.files:
            data = _yaml(other, path)
            piles = {pile["name"] for pile in data["piles"] if pile.get("items")}
            if data.get("owner", name) != name or not piles:
                raise ValueError(f"empty or mismatched drills {path}")
            requested = re.findall(r"^::drills[ \t]+([\w.-]+)", body, re.M)
            missing.update(f"{path}#{key}" for key in set(requested) - piles)
            views[drills] = other
            gather(other, [path], set(_drill_links(other, data)))
        else:
            missing.add(path)
    gather(tree, own, row.get("references", []))
    # Check even binary diagrams and banks without interpreting their contents.
    objects = sorted(set(refs.values()))
    check = subprocess.run(["git", "-C", str(astra.ROOT), "cat-file", "--batch-check=%(objecttype)"],
                           input="".join(pin(oid) + "\n" for oid in objects), text=True, capture_output=True)
    if check.returncode or check.stdout.splitlines() != ["blob"] * len(objects):
        raise ValueError(f"{unit}: unavailable source blobs")
    return dict(id=row["id"], unit=unit, source=tree.sha, assignment_sha=assignment_sha,
                versions={u: view.sha for u, view in views.items()},
                fingerprints={u: view.fingerprint(u) for u, view in views.items()},
                assigned=assigned, references={p: refs[p] for p in sorted(refs.keys() - assigned.keys())},
                missing=sorted(missing))
