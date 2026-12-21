"""Read-only coverage of the commissioned units and their current allocation."""
from collections import Counter
import hashlib
import json
import re

import yaml

from commission import DATA, ROOT
from source import LIB, sources, unique


def selection(inventory, args):
    if args.cluster is not None:
        units = {k: v for k, v in inventory["units"].items()
                 if k.startswith(f"G.{args.cluster}.")}
        if args.passage or not units:
            raise ValueError("specify a legacy cluster without a passage")
        return units
    if args.edition not in inventory["editions"]:
        raise ValueError("unknown edition")
    units = {k: v for k, v in inventory["units"].items() if k.startswith(args.edition + ".")}
    if args.passage:
        if units.get(args.passage, {}).get("kind") != "passage":
            raise ValueError("unknown passage in this edition")
        units = {k: v for k, v in units.items()
                 if k == args.passage or v.get("passage") == args.passage}
    return units


def digest(paths, *, match=None, root=ROOT):
    """Fingerprint exact public inputs, including the names of the files."""
    h = hashlib.sha256()
    for path in sorted(paths):
        file = root / path
        if not file.resolve().is_relative_to(root):
            raise ValueError("use only public files in the checkout")
        if not file.is_file():
            return None
        h.update(path.encode() + b"\x00" + hashlib.sha256(file.read_bytes()).digest())
    if match is not None:
        h.update(json.dumps(match, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode())
    return h.hexdigest()


def atom_path(atom):
    return f"library/atoms/{atom['cluster']}/{atom['id']}.yaml"


def proof_statement(atom, atoms):
    """Resolve the target for hashing only. Its owning map keeps all counts."""
    key = atom.get("proves")
    if atom.get("kind") != "proof" or not key:
        return None
    target = atoms.get(key)
    if target is None:
        # A proof can supply a result quoted in a different passage. Look up
        # only the exact live ID, never a source marker or alias.
        if not re.fullmatch(r"[a-zA-Z0-9._-]+", key):
            return None
        paths = list((LIB / "atoms").glob(f"*/{key}.yaml"))
        if len(paths) != 1:
            return None
        target = yaml.load(paths[0].read_text(), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        if (not isinstance(target, dict) or target.get("id") != key
                or target.get("cluster") != paths[0].parent.name):
            return None
    return target if target.get("kind") == "statement" else None


class LeanImports:
    """Read project headers once per source map, without loading the Lean cache."""

    def __init__(self, root):
        self.root = root
        self.headers = {}

    def direct(self, path):
        if path in self.headers:
            return self.headers[path]
        file = self.root / path
        if not file.resolve().is_relative_to(self.root):
            raise ValueError("use only public files in the checkout")
        if not file.is_file():
            return None
        imports = set()
        # Project modules put each import on a line in the header. Comments
        # can span lines or nest. Ignore examples after the header.
        depth = 0
        for line in file.read_text(encoding="utf-8").splitlines():
            text = ""
            for piece in re.split(r"(/-|-/|--)", line):
                if piece == "/-":
                    depth += 1
                elif piece == "-/" and depth:
                    depth -= 1
                elif not depth:
                    if piece == "--":
                        break
                    text += piece
            words = text.split()
            if not words or words[0] in {"module", "prelude"}:
                continue
            if "import" not in words or not set(words[:words.index("import")]) <= {"public", "meta"}:
                break
            for module in words[words.index("import") + 1:]:
                if module == "Arche" or module.startswith("Arche."):
                    imports.add("lean/" + module.replace(".", "/") + ".lean")
        self.headers[path] = imports
        return imports

    def reaches(self, test, source):
        # The public umbrella imports many unrelated modules. Only require
        # an actual path to this certificate, including direct test imports.
        seen, pending = set(), [test]
        while pending:
            path = pending.pop()
            if path in seen:
                continue
            seen.add(path)
            imports = self.direct(path) or set()
            if source in imports:
                return True
            pending.extend(imports - seen)
        return False

    def dependencies(self, source):
        seen, pending = set(), [source]
        while pending:
            path = pending.pop()
            if path in seen:
                continue
            seen.add(path)
            imports = self.direct(path)
            if imports is None:
                return None
            pending.extend(imports - seen)
        return seen - {source}


def import_inputs(atom, target, test, project):
    """Capture the same inputs for a new check and for later comparison."""
    root = project.root
    source = atom["lean"]["path"]
    files = [atom_path(atom), atom_path(target), source, test,
             "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"]
    direct = digest(files, root=root)
    dependencies = project.dependencies(source)
    if not direct or dependencies is None or not project.reaches(test, source):
        return None
    inputs = dict(sha256=direct)
    if dependencies:
        inputs["local_imports"] = dict(version=1, sha256=digest(dependencies, root=root))
    return inputs


def proof_imports(notes, atoms, formal):
    project = LeanImports(ROOT)
    for key, check in notes.get("imports", {}).items():
        atom = atoms.get(key, {})
        lean = atom.get("lean", {})
        target = proof_statement(atom, atoms)
        state, current = "stale", None
        if target and lean.get("declaration") == check["declaration"]:
            current = import_inputs(atom, target, check["test"], project)
            recorded = {k: check[k] for k in ("sha256", "local_imports") if k in check}
            # A boolean is not a valid format version, even though True == 1.
            if json.dumps(current, sort_keys=True) == json.dumps(recorded, sort_keys=True):
                state = {"passed": "scope-limited", "failed": "failed",
                         "interrupted": "interrupted"}[check["result"]]
        formal["checks"][key] = dict(check, status=state, current_inputs=current)


def attach_step(unit, part, note, atoms, formal):
    step = note["step"]
    proof = step["argument"]
    outputs = [s["output"] for s in atoms.get(proof, {}).get("steps", []) if s["id"] == step["id"]]
    linked = any(edge["atom"] == proof for s in part["solutions"]
                 for edge in atoms[s].get("requires", []))
    if len(outputs) == 1:
        step["output"] = outputs[0]
    part["step"] = step
    if not linked or not outputs or step.get("requires", proof) not in atoms:
        part["status"] = "missing"
    elif "status" in note:
        part["status"] = note["status"]

    # A match concerns the solution and the exact printed uses. The formal
    # check has its own scope and can survive a change to the problem.
    if "matches" not in note:
        return
    matches = note["matches"]
    paths = [f"library/sources/{unit}.json"]
    # Include the full proof (in particular the output of this step) and its target.
    target = atoms.get(proof, {}).get("proves")
    inputs = [part["problem"], *part["solutions"], proof, target]
    paths.extend(atom_path(atoms[key]) for key in inputs if key in atoms)
    match = dict(argument=proof, id=step["id"], matches=matches)
    current = (linked and target in atoms and len(outputs) == 1 and set(matches) <= set(part["occurrences"])
               and digest(paths, match=match) == note["match_sha256"])
    part.update(matches=matches, match_status="matched" if current else "stale")
    formal["matched_occurrences"]["of"] += len(matches)
    if current and formal["checks"].get(proof, {}).get("status") == "scope-limited":
        formal["matched_occurrences"]["import_checked"] += len(matches)


def exercise_detail(record, atoms, formal, readings):
    unit = record["unit"]
    supplement = DATA / "coverage" / f"{unit}.json"
    notes = json.loads(supplement.read_text(), object_pairs_hook=unique) if supplement.is_file() else {}
    for key in record["successors"].values():
        for path in (LIB / "atoms").glob(f"*/{key}.yaml"):
            atom = yaml.load(path.read_text(), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
            if key in atoms or atom["id"] != key:
                raise ValueError(f"{unit}: ambiguous atom {key}")
            atoms[key] = atom

    for key, reading in notes.get("readings", {}).items():
        current = key in atoms and digest([atom_path(atoms[key])]) == reading["sha256"]
        status = {"independent": "scope-limited", "writer-briefed": "writer-briefed"}[reading["role"]]
        readings[key] = dict(reading, status=status if current else "stale")
    proof_imports(notes, atoms, formal)
    parts = {}
    for part, key in record["successors"].items():
        if atoms.get(key, {}).get("kind") != "problem":
            continue
        occurrences = [name for name, row in record["occurrences"].items() if part in row["parts"]]
        solutions = [s for s, atom in atoms.items() if atom.get("solves") == key]
        parts[part] = dict(problem=key, occurrences=occurrences, solutions=solutions,
                           status=atoms[key]["status"] if solutions else "missing")
    for name, note in notes.get("parts", {}).items():
        if "argument" not in note["step"]:
            parts[name] = note
            continue
        part = parts.setdefault(name, dict(problem=record["successors"][name],
                                           occurrences=[], solutions=[], status="missing"))
        attach_step(unit, part, note, atoms, formal)
    return dict(parts=parts, gaps=record["gaps"], guide=notes.get("guide"),
                occurrences=record["occurrences"])


def return_rows(units, rows, args):
    baseline = {key for u in units.values() for key in u["ids"]}
    atoms = {}
    for path in (LIB / "atoms" / args.cluster).glob("*.yaml"):
        atom = yaml.load(path.read_text(), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        if path.stem != atom["id"] or atom["cluster"] != args.cluster:
            raise ValueError(f"{path.stem}: inconsistent atom identity")
        atoms[path.stem] = atom
    for unit, item in units.items():
        row = rows[unit]
        row["source"] = "partial" if set(item["ids"]) - atoms.keys() else "present"
    source = dict(cluster=args.cluster, added=sorted(atoms.keys() - baseline),
                  missing=sorted(baseline - atoms.keys()),
                  baseline_ids=dict(of=len(baseline), present=len(baseline & atoms.keys())))
    return source, baseline | atoms.keys(), atoms


def blueprints(clusters):
    walk = json.loads((LIB / "migration/crosswalk.json").read_text())
    ledger = json.loads((LIB / "migration/target-status.json").read_text())
    live = {path.stem for path in (LIB / "atoms").glob("*/*.yaml")}
    report = {}
    for name in sorted(clusters):
        cluster = json.loads((LIB / "clusters" / f"{name}.json").read_text())
        anchors = {a["id"] for a in cluster.get("anchors", [])}
        for family in cluster.get("families", {}).values():
            anchors.update(family)
        counts = Counter()
        aliases, residuals = {}, {}
        for key in sorted(anchors):
            target = ledger.get(key, {})
            matches = [a for a in walk.get(key, []) if a in live]
            if target.get("state") == "planned":
                residuals[key] = target
                counts["planned"] += 1
            elif key in live:
                counts["direct"] += 1
            elif matches:
                aliases[key] = matches
                counts["alias"] += 1
            else:
                counts["missing"] += 1
        report[name] = dict(anchors=dict(counts, of=len(anchors)), aliases=aliases, residuals=residuals)
    return report


def edition_rows(inventory, units, rows, result, args, inspect):
    expected = set()
    atoms = {}
    edition = inventory["editions"][args.edition]
    informal = []
    passage_maps = []
    blocks = {k: v for k, v in units.items() if v["kind"] == "passage"}
    for _, record in sources(LIB):
        unit = record["unit"]
        passage = record["passage"]
        prompt = record["occurrences"][unit]
        # An occurrence may continue beyond its owner's four-page block.
        # Link from every affected block, including a filtered view of just that
        # block. Only the owner contributes successors, practice or proof counts.
        backlinks = {}
        if passage.startswith(args.edition + "."):
            for key, occurrence in record["occurrences"].items():
                if "pdf" not in occurrence:
                    continue
                first, last = occurrence["pdf"]
                for other, block in blocks.items():
                    if other != passage and first <= block["through"] and last >= block["page"]:
                        backlinks.setdefault(other, []).append(key)
        if unit not in units and passage not in units and not backlinks:
            continue
        block = inventory["units"][passage]
        numbered = unit in inventory["units"]
        if numbered:
            start = inventory["units"][unit]
            located = (start["passage"] == passage and
                       (start["page"], start["y"]) == (prompt["pdf"][0], prompt["y"]))
        else:
            prefix = passage + ("." if prompt["role"] == "passage" else ".q")
            located = unit.startswith(prefix) and block["page"] <= prompt["pdf"][0] <= block["through"]
        if (not located or record["assignment"] != block["assignment"]
                or record["edition"]["code"] != args.edition
                or any(record["edition"][k] != edition[k] for k in ("sha256", "pages"))):
            raise ValueError(f"{unit}: map differs from commissioned heading")

        for other, names in backlinks.items():
            rows[other].setdefault("backlinks", {})[unit] = dict(owner=passage, occurrences=names)
        if passage not in units:
            continue
        rows[passage]["source"] = "partial"
        expected.update(record["successors"].values())
        detail = exercise_detail(record, atoms, result["formal"], result["review"]["readings"])
        if numbered:
            row = rows[unit]
            row.update(source="mapped", answers=[
                name for name, item in record["occurrences"].items() if item["role"] == "supplied-answer"])
            if unit == args.focus:
                result["detail"] = detail
        else:
            if prompt["role"] == "passage":
                passage_maps.append(unit)
                group = "passage_maps"
            else:
                informal.append(unit)
                group = "informal"
            row = rows[passage]
            if passage == args.focus:
                result.setdefault("detail", {}).setdefault(group, {})[unit] = detail
        if inspect:
            inspect(row, record, detail, atoms, result["formal"]["checks"], result["review"]["readings"])
        for key, part in detail["parts"].items():
            label = key if numbered else f"{unit}/{key}"
            row.setdefault("parts", {})[label] = part["status"]
            if part["status"] == "missing":
                row.setdefault("unsolved", []).append(label)

    starts = [row for row in rows.values() if row["kind"] == "exercise"]
    passages = [row for row in rows.values() if row["kind"] == "passage"]
    source = dict(edition=args.edition, informal=informal, pages=sum(
        v["through"] - v["page"] + 1 for v in units.values() if v["kind"] == "passage"),
        passages=dict(Counter(row["source"] for row in passages), of=len(passages)),
        starts=dict(Counter(row["source"] for row in starts), of=len(starts)),
        answers=dict(of=len(starts), with_printed_answer=sum(bool(r.get("answers")) for r in starts)))
    if passage_maps:
        source["passage_maps"] = passage_maps
    result["source"] = source
    return expected, atoms


def coverage_report(inventory, units, allocation, args, *, inspect=None):
    rows = {k: dict(kind=u["kind"], assignment=u["assignment"], issue=u["issue"],
                    source="missing") for k, u in units.items()}
    if args.part and not args.focus:
        raise ValueError("specify --unit before choosing a part")
    if args.focus and args.focus not in rows:
        raise ValueError("unit outside the selected list")
    formal = dict(checks={}, matched_occurrences=dict(of=0, import_checked=0))
    result = dict(rows=rows, allocation=allocation, formal=formal, review=dict(readings={}))
    for key, task in allocation["work"].items():
        rows[task["unit"]].setdefault("allocation", {})[key] = task["state"]
    allocation["journal"] = "supplied" if args.journal else "initial"
    states = allocation.pop("counts")
    allocation["states"] = dict(states, of=sum(states.values()))
    del allocation["work"]

    if args.cluster:
        result["source"], expected, atoms = return_rows(units, rows, args)
    else:
        expected, atoms = edition_rows(inventory, units, rows, result, args, inspect)
    result["blueprint"] = blueprints({a["cluster"] for a in atoms.values()})
    status = Counter(atoms[key]["status"] if key in atoms else "missing" for key in expected)
    result["mathematics"] = dict(atoms=dict(status, of=len(expected)))
    if args.edition:
        parts = Counter(state for row in rows.values() for state in row.get("parts", {}).values())
        result["mathematics"]["parts"] = dict(parts, of=sum(parts.values()))
    readings = result["review"]["readings"]
    statuses = Counter(readings.get(k, {}).get("status", "unassessed") for k in expected)
    result["review"]["atoms"] = dict(statuses, of=len(expected))
    proofs = {k for k, a in atoms.items() if a["kind"] == "proof"}
    checked = {k for k, c in formal["checks"].items() if c["status"] == "scope-limited"}
    formal["proofs"] = dict(of=len(proofs), linked=sum("lean" in atoms[k] for k in proofs),
                            import_checked=len(checked & proofs))
    problems = {key for key, a in atoms.items() if a["kind"] == "problem"}
    solved = {a["solves"] for a in atoms.values() if a["kind"] == "solution"} & problems
    result["practice"] = dict(of=len(problems), with_solution=len(solved), missing=len(problems - solved))
    result["unsolved"] = {k: row["unsolved"] for k, row in rows.items() if "unsolved" in row}
    # The catalogue has only draft atoms and the journal has no unit release
    # verdicts. Neither a source match nor an allocation finish supplies one.
    for row in rows.values():
        row["release"] = "unassessed"
    release = Counter(row["release"] for row in rows.values())
    result["release"] = dict(release, of=len(rows), completed=release["completed"],
                             owner_acceptance="unassessed")
    if args.focus:
        if args.cluster:
            fields = ("id", "status", "kind", "source", "proves", "refutes", "solves", "lean")
            parts = {}
            for key in units[args.focus]["ids"]:
                atom = atoms.get(key, dict(id=key, status="missing"))
                parts[key] = {field: atom[field] for field in fields if field in atom}
            result["detail"] = dict(rows[args.focus], parts=parts)
        detail = result.setdefault("detail", rows[args.focus])
        # A passage can host its own questions and continue an earlier argument.
        if "backlinks" in rows[args.focus]:
            detail["backlinks"] = rows[args.focus]["backlinks"]
        if args.part:
            if "informal" in detail or "passage_maps" in detail:
                name, _, part = args.part.partition("/")
                group = "passage_maps" if name in detail.get("passage_maps", {}) else "informal"
                result["detail"] = detail[group][name]["parts"][part]
            else:
                result["detail"] = detail["parts"][args.part]
        back = []
        for field in ("edition", "cluster", "passage", "sources"):
            if value := getattr(args, field):
                back.extend(["--" + field, value])
        result["return_to"] = back
    if args.summary:
        del result["rows"]
    return result
