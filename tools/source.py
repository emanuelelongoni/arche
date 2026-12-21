"""Follow a public source occurrence or a draft atom back to its source."""
import argparse
import hashlib
import json
import os
import re
import tempfile
from importlib.metadata import version
from pathlib import Path

import yaml


LIB = Path(__file__).resolve().parents[1] / "library"
# Digests of source maps that have passed the schema. A lookup starts a new process
# and would otherwise validate every map again, which was most of its running time.
CACHE = LIB.parent / ".cache/valid-sources.json"


def unique(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("Duplicate source key")
    return result


def remembered():
    try:
        return set(json.loads(CACHE.read_text(encoding="utf-8")))
    except (OSError, ValueError, TypeError):
        return set()  # No cache, or an unreadable one: validate everything.


def remember(digests):
    try:
        CACHE.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=CACHE.parent, delete=False) as out:
            # Another process may have written since this one read. Start again from
            # this run alone once the file is mostly maps that have since changed.
            merged = digests | remembered()
            json.dump(sorted(merged if len(merged) < 5000 else digests), out)
        os.replace(out.name, CACHE)
    except OSError:
        pass  # A read-only checkout still works, without the saving.


def sources(library, cache=True):
    """Every public source map, checked. With cache=False the schema is applied to each map again.

    Only the schema check is remembered, by a digest of the schema, the jsonschema
    version and the exact bytes of the map. Every other check below runs each time.
    """
    schema = (LIB.parent / "schema/source.schema.json").read_bytes()
    seal = hashlib.sha256(schema + version("jsonschema").encode()).digest()
    known = remembered() if cache else set()
    seen = set()
    validator = None
    records = {}
    for path in sorted((library / "sources").glob("*.json")):
        text = path.read_bytes()
        record = json.loads(text.decode("utf-8"), object_pairs_hook=unique)
        digest = hashlib.sha256(seal + text).hexdigest()
        if digest not in known:
            if validator is None:
                from jsonschema import Draft202012Validator
                validator = Draft202012Validator(json.loads(schema))
            error = next(validator.iter_errors(record), None)
            if error:
                raise ValueError(f"{path.stem}: invalid public source at {error.json_path}")
        seen.add(digest)
        rows = record["occurrences"]
        heading = rows.get(path.stem, {}).get("role")
        if path.stem != record["unit"] or heading not in {"prompt", "passage"}:
            raise ValueError(f"{path.stem}: missing exercise heading")
        if heading == "passage" and not path.stem.startswith(record["passage"] + "."):
            raise ValueError(f"{path.stem}: passage heading outside its passage unit")
        if len({row["order"] for row in rows.values()}) != len(rows):
            raise ValueError(f"{path.stem}: duplicate reading position")
        for key, row in rows.items():
            if row["role"] == "supplied-answer":
                if heading != "prompt":
                    raise ValueError(f"{key}: unresolved answer for {path.stem}")
                # Never infer a mismatched pairing from adjacency or numbering.
                if row["label"] != rows[path.stem]["label"] or "pairing" in row:
                    if row.get("pairing", {}).get("prompt") != path.stem:
                        raise ValueError(f"{key}: unresolved answer for {path.stem}")
            if "pdf" in row:
                first, last = row["pdf"]
                if not first <= last <= record["edition"]["pages"] or row["printed"][0] > row["printed"][1]:
                    raise ValueError(f"{key}: invalid page interval")
        # A successor belongs to this edition only if it occurs here. Another
        # edition can reuse it, but cannot supply the owner's missing occurrence.
        local = {part for row in rows.values() for part in row["parts"]}
        missing = record["successors"].keys() - local
        if missing:
            raise ValueError(f"{path.stem}: no local occurrence for {sorted(missing)}")
        records[path.stem] = (path, record)
    if cache and not seen <= known:
        remember(seen)
    for path, record in records.values():
        for part, unit in record.get("reuses", {}).items():
            owner = records.get(unit)
            if (not owner or part not in record["successors"]
                    or part in owner[1].get("reuses", {})
                    or owner[1]["edition"]["code"] == record["edition"]["code"]
                    or owner[1]["successors"].get(part) != record["successors"][part]):
                raise ValueError(f"{path.stem}: unresolved reuse of {unit}/{part}")
        yield path, record


def mapped_witnesses(claim, records):
    """Only on a direct claim lookup, reverse refutes across all edition maps."""
    mapped = {key for record in records for key in record["successors"].values()}
    witnesses = set()
    for path in (LIB / "atoms").glob("*/*.yaml"):
        if path.stem not in mapped:
            continue
        atom = yaml.load(path.read_text(encoding="utf-8"), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        if atom["kind"] == "witness" and atom["refutes"] == claim:
            witnesses.add(atom["id"])
    return sorted(witnesses)


def trace(key):
    records = [record for _, record in sources(LIB)]
    for record in records:
        occurrences = record["occurrences"]
        successors = record["successors"]
        if key in occurrences:
            appearances = [key]
        elif key in successors.values():
            appearances = [name for name, row in occurrences.items()
                           if any(successors[p] == key for p in row["parts"])]
        else:
            continue
        related = []
        if key in successors.values():
            if any(successors[p] == key for p in record.get("reuses", {})):
                continue  # Keep private lookup and import matching on the owning edition.
            for other in records:
                if other is record or key not in other["successors"].values():
                    continue
                names = [name for name, row in other["occurrences"].items()
                         if any(other["successors"][p] == key for p in row["parts"])]
                appearances.extend(names)
                related.append(dict(unit=other["unit"], edition=other["edition"],
                                    occurrences={n: other["occurrences"][n] for n in names}))
        atoms = {}
        for target in successors.values():
            file, = (LIB / "atoms").glob(f"*/{target}.yaml")
            atom = yaml.load(file.read_text(encoding="utf-8"), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
            atoms[target] = {field: atom[field] for field in ("kind", "status", "body")}
            if atom["kind"] == "witness":
                atoms[target].update({k: atom[k] for k in ("refutes", "requires", "lean") if k in atom})
            elif target == key and atom["kind"] == "refuted-claim":
                atoms[target]["refuted_by"] = mapped_witnesses(key, records)
        report = dict(record, appearances=appearances, atoms=atoms, private="not-requested")
        if related:
            report["other_editions"] = related
        return report
    # A legacy document, marker or live successor resolves through the original
    # crosswalk. Keep this archive separate from edition and PDF attribution.
    root = LIB / "migration"
    walk = json.loads((root / "crosswalk.json").read_text(encoding="utf-8"))
    labels = {label for label, ids in walk.items() if label == key or key in ids}
    archive = {}
    for path in sorted((root / "lessons").rglob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        name = record["frontmatter"]["id"]
        links = {k: walk[k] for k in record["units"] if name == key or k in labels}
        if links or name == key:
            archive[name] = dict(path=path.relative_to(LIB.parent).as_posix(), successors=links)
    if not archive:
        return {"error": "unknown-source"}
    revision = json.loads((root / "revision.json").read_text(encoding="utf-8"))
    return dict(archive=archive, revision=revision["revision"])


def reconcile(report, imports):
    """Match independent observations to public occurrences without changing the map."""
    printed = {k: v for k, v in report["occurrences"].items() if "pdf" in v}
    remaining = {k: set(v["parts"]) for k, v in printed.items()}
    # An import is local to one edition. Its aliases must still respect every
    # published occurrence and successor, including those absent from this trace.
    reserved = {path.stem for path in (LIB / "atoms").glob("*/*.yaml")}
    for _, record in sources(LIB):
        reserved.update(record["occurrences"])
        reserved.update(record["successors"].values())
    aliases = {}
    for path in imports:
        data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)
        if any(data[k] != report["edition"][k] for k in ("code", "sha256")):
            return "changed-edition"
        for row in data["occurrences"]:
            fields = ("role", "section", "label", "pdf", "printed", "y")
            matches = [name for name, old in printed.items()
                       if all(row[k] == old[k] for k in fields)]
            if len(matches) != 1:
                return "unmatched-heading"
            key, = matches
            alias = row["id"]
            if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9.-]*", alias):
                return "invalid-import"
            if (alias != key and alias in reserved) or aliases.setdefault(alias, key) != key:
                return "conflicting-alias"
            if not isinstance(row["parts"], dict):
                return "invalid-import"
            for part, target in row["parts"].items():
                if part not in printed[key]["parts"] or report["successors"][part] != target:
                    return "conflicting-target"
                remaining[key].discard(part)
    report["aliases"] = dict(sorted(aliases.items()))
    report["missing"] = {k: sorted(v) for k, v in remaining.items() if v}


def resolve(report, copy):
    digest = hashlib.sha256()
    try:
        with copy.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
    except OSError:
        return "unavailable"
    if digest.hexdigest() != report["edition"]["sha256"]:
        return "changed-edition"
    report["locator"] = {
        name: {"page": row["pdf"][0], "y": row["y"]}
        for name, row in report["occurrences"].items() if "pdf" in row
    }
    return "matched"


if __name__ == "__main__":
    import book_index

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("key")
    parser.add_argument("--copy", type=Path, help="check the fingerprint of a private PDF")
    parser.add_argument("--import", dest="imports", action="append", type=Path,
                        help="compare one or more independent source readings")
    args = parser.parse_args()
    try:
        report = trace(args.key)
    except (OSError, KeyError, TypeError, ValueError, yaml.YAMLError):
        report = {"error": "invalid-public-map"}
    try:
        places = book_index.lookup(args.key)
    except (OSError, LookupError, TypeError, ValueError):
        # tools/book_index.py --check names the fault. A source map stays readable without the index.
        places = "invalid-book-index"
    if places and report.get("error") != "invalid-public-map":
        # A book index names older atoms too, and units without a source map.
        if places != "invalid-book-index":
            report.pop("error", None)
        report["book_index"] = places
    if "edition" not in report:
        if (args.copy or args.imports) and "error" not in report:
            report["error"] = "no-edition"
        print(json.dumps(report, indent=2, ensure_ascii=False))
        raise SystemExit("error" in report)
    if args.imports:
        try:
            error = reconcile(report, args.imports)
        except (OSError, KeyError, TypeError, ValueError):
            error = "invalid-import"
        if error:
            report["error"] = error
    if args.copy and "error" not in report:
        report["private"] = resolve(report, args.copy)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    raise SystemExit("error" in report or bool(report.get("missing"))
                     or report["private"] not in ("matched", "not-requested"))
