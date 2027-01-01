"""Validate the public atom catalogue, migration crosswalk and unresolved citation ledger."""
import argparse
import json
import re
from collections import Counter, defaultdict
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator

from source import sources

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"

# A lost LaTeX backslash: "§subseteq", "§Gamma", "§{". A section sign before a number,
# a Roman numeral or a second § ("§3.1", "§IV", "§§5–6") is ordinary text.
LOST_BACKSLASH = re.compile(r"§(?:[a-z]\w*|[A-Z][a-z]\w*|[{}|,;!])")


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check_prerequisites(catalog, mapped):
    prerequisites = {key: [edge["atom"] for edge in atom.get("requires", [])]
                     for key, atom in catalog.items() if atom.get("requires")}
    # The inherited catalogue has its own curation queue. A new reading
    # must not turn even an inherited refuted claim into a prerequisite.
    readings = {k for k, a in catalog.items()
                if k in mapped or a["source"]["path"].startswith("library/evidence/")}
    refuted = {k: k for k, a in catalog.items() if a["kind"] == "refuted-claim"}
    try:
        for key in TopologicalSorter(prerequisites).static_order():
            for target in prerequisites.get(key, []):
                if target not in refuted:
                    continue
                path = f"{key} -> {refuted[target]}"
                if key in readings:
                    raise ValueError(f"refuted-claim cannot be a prerequisite: {path}")
                refuted[key] = path
                break
    except CycleError as error:
        cycle = " -> ".join(error.args[1])
        raise ValueError(f"Circular prerequisites: {cycle}") from error

    # Optional hints have their own prerequisites. Never make these
    # prerequisites of the question itself.
    for key in sorted(readings):
        for number, hint in enumerate(catalog[key].get("task", {}).get("hints", []), 1):
            if isinstance(hint, dict):
                for edge in hint.get("requires", []):
                    target = edge.get("atom") if isinstance(edge, dict) else edge
                    if target in refuted:
                        raise ValueError(f"{key} hint {number}: refuted-claim cannot be a prerequisite: {refuted[target]}")


def check(emit_lean_checks=False, report=False):
    validator = Draft202012Validator(read_json(ROOT / "schema/atom.schema.json"))
    catalog = {}
    for path in sorted((LIB / "atoms").glob("*/*.yaml")):
        text = path.read_text(encoding="utf-8")
        if lost := LOST_BACKSLASH.search(text):
            line = text.count("\n", 0, lost.start()) + 1
            raise ValueError(f"{path}:{line}: '{lost.group(0)}' has § where a LaTeX backslash belongs")
        atom = yaml.load(text, Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        validator.validate(atom)
        key = atom["id"]
        if key in catalog or path.stem != key or atom["cluster"] != path.parent.name:
            raise ValueError(f"{path}: inconsistent or duplicate identity")
        catalog[key] = atom

    # Source-document mentions can resolve through the archive. Every mathematical
    # edge above or below still resolves exclusively through the live atom catalogue.
    documents = {}
    markers = set()
    for path in (LIB / "migration/lessons").rglob("*.json"):
        record = read_json(path)
        doc_id = record["frontmatter"]["id"]
        if doc_id in documents or doc_id in catalog:
            raise ValueError(f"{path}: ambiguous source document ID {doc_id}")
        documents[doc_id] = path.relative_to(LIB).as_posix()
        markers.update(record["units"])

    status = read_json(LIB / "migration/target-status.json")
    for doc_id, target in status.items():
        if target["state"] == "source-document" and documents.get(doc_id) != target["document"]:
            raise ValueError(f"{doc_id}: invalid archived document location")
    occurrences = set()
    mapped = defaultdict(set)
    for path, record in sources(LIB, cache=False):  # the validator trusts no earlier run
        for part, key in record["successors"].items():
            owner = record.get("reuses", {}).get(part, path.stem)
            path_key = path.with_name(owner + ".json").relative_to(LIB.parent).as_posix()
            if key not in catalog or catalog[key]["source"] != {"path": path_key, "part": part}:
                raise ValueError(f"{record['unit']}: invalid successor for {part} ({key})")
        for name, row in record["occurrences"].items():
            if name in documents or name in catalog or name in occurrences:
                raise ValueError(f"{path}: ambiguous source occurrence {name}")
            occurrences.add(name)
            for part in row["parts"]:
                key = record["successors"].get(part)
                if key is None:
                    raise ValueError(f"{name}: missing successor for {part}")
                mapped[key].add(name)
    cited_occurrences = set()
    cited_documents = set()
    missing = defaultdict(set)
    for key, atom in catalog.items():
        if "part" in atom["source"]:
            if key not in mapped or mapped[key] != occurrences.intersection(atom["references"]):
                raise ValueError(f"{key}: invalid source correspondence for {atom['source']['part']}")
        for field, targets in (("proves", {"statement"}), ("solves", {"problem"}),
                               ("refutes", {"refuted-claim"}), ("object", {"object"}),
                               ("about", {"object"})):
            if field in atom and catalog.get(atom[field], {}).get("kind") not in targets:
                raise ValueError(f"{key}: invalid {field} target")
        for field in ("compares", "source_proof_group"):
            for ref in atom.get(field, []):
                if catalog[ref]["kind"] != "proof":
                    raise ValueError(f"{key}: {field} includes {ref}")
        for item in atom.get("requires", []):
            if item["atom"] not in catalog or item["atom"] == key:
                raise ValueError(f"{key}: invalid required atom {item['atom']}")
        for ref in atom["references"]:
            if ref in documents:
                cited_documents.add(ref)
            elif ref in occurrences:
                cited_occurrences.add(ref)
            elif ref not in catalog:
                missing[ref].add(key)
        link = atom.get("lean")
        if link:
            qualified = link["declaration"]
            path = ROOT / link["path"]
            name = qualified.rsplit(".", 1)[-1]
            if not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", qualified):
                raise ValueError(f"{key}: invalid qualified Lean name {qualified}")
            if name not in path.read_text():
                raise ValueError(f"{key}: missing certificate declaration {qualified}")

        preceding = set()
        for step in atom.get("steps", []):
            if step["id"] in preceding or not set(step.get("after", [])) <= preceding:
                raise ValueError(f"{key}: invalid local proof step")
            if "technique" in step and catalog[step["technique"]]["kind"] != "technique":
                raise ValueError(f"{key}: invalid technique occurrence")
            preceding.add(step["id"])

        # The fields of the gluing contract. All are optional, so that the inherited
        # catalogue stays valid; an atom that records one must record it consistently.
        if atom.get("title", "").endswith(".") or "\n" in atom.get("title", "") + atom.get("gist", ""):
            raise ValueError(f"{key}: a title has no final full stop, and title and gist are one line each")
        if "title" in atom and re.match(r"\s*(\*\*[^*\n]+\*\*\s*$|#)", atom["body"].split("\n", 1)[0]):
            raise ValueError(f"{key}: the body of a titled atom must not open with its own heading")
        if "title" in atom:
            for ref in re.findall(r"\[\[([^\]|#]+)", atom["body"] + atom.get("gist", "")):
                if ref not in catalog:
                    raise ValueError(f"{key}: tagged reference [[{ref}]] does not resolve")
        position = 0
        names = set()
        for part in atom.get("parts", []):
            # A part begins at a line of the body holding its title alone, in italics.
            found = re.search(rf"(?m)^\*{re.escape(part['title'])}\.?\*[ \t]*$", atom["body"][position:])
            if part["id"] in names or not found:
                raise ValueError(f"{key}: part {part['id']} is repeated, out of order, or has no heading line in the body")
            names.add(part["id"])
            position += found.end()
        for row in atom.get("hypotheses", []):
            if not set(row["used_in"]) <= preceding or not (row["used_in"] or row.get("note")):
                raise ValueError(f"{key}: hypothesis {row['hypothesis']!r} names an unknown step, or is unused without a note")
        for tag in atom.get("techniques", []):
            span = tag.get("span", "whole")
            if span != "whole" and (not set(span) <= preceding or "steps" not in atom):
                raise ValueError(f"{key}: technique span {span} names an unknown step")
            if "span" in tag and catalog.get(tag["atom"], {}).get("kind") != "technique":
                raise ValueError(f"{key}: a technique tag with a span must name a technique atom")
        for target in atom.get("components", []):
            if target == key or catalog.get(target, {}).get("kind") != "technique":
                raise ValueError(f"{key}: component {target} is not another technique atom")
        for row in atom.get("exercises", []):
            if row["atom"] == key or catalog.get(row["atom"], {}).get("kind") is None:
                raise ValueError(f"{key}: exercises an unknown atom {row['atom']}")

    check_prerequisites(catalog, mapped)

    technique_edges = set()
    relations = (dict(edge, source=key) for key, atom in catalog.items() for edge in atom.get("relations", []))
    for relation in relations:
        if not relation["reason"] or any(relation[side] not in catalog for side in ("source", "target")):
            raise ValueError(f"Unresolved relation {relation}")
        if relation["relation"] in {"example-of", "non-example-of"}:
            if catalog[relation["source"]]["kind"] not in {"object", "example", "witness"} or catalog[relation["target"]]["kind"] != "definition":
                raise ValueError(f"Invalid definitional example {relation}")
        if relation["relation"] in {"confusable-with", "catalogue-instance"}:
            technique_edges.add((relation["source"], relation["relation"], relation["target"]))
            if catalog[relation["source"]]["kind"] != "technique":
                raise ValueError(f"Invalid technique source {relation}")
        if relation["relation"] == "confusable-with" and catalog[relation["target"]]["kind"] != "technique":
            raise ValueError(f"Invalid technique neighbour {relation}")
    expected_edges = set()
    pending_techniques = set()
    for key, atom in catalog.items():
        if atom["kind"] != "technique":
            continue
        for field, role in (("near", "confusable-with"), ("instances", "catalogue-instance")):
            for target in atom.get("details", {}).get(field, []):
                if target in catalog:
                    expected_edges.add((key, role, target))
                else:
                    pending_techniques.add((key, field, target))
    pending_records = read_json(LIB / "migration/pending-technique-links.json")
    if technique_edges != expected_edges or pending_techniques != {
        (r["technique"], r["field"], r["source_target"]) for r in pending_records
    }:
        raise ValueError("Technique relations or pending ledger differ from the catalogue")

    ledger = read_json(LIB / "migration/pending-references.json")
    if dict(missing) != {key: set(values) for key, values in ledger.items()}:
        raise ValueError("Unresolved citation ledger differs from atom references")
    crosswalk = read_json(LIB / "migration/crosswalk.json")
    if markers != crosswalk.keys():
        raise ValueError("Source marker inventory differs from the crosswalk")
    for key, ids in crosswalk.items():
        if not ids or any(i not in catalog for i in ids):
            raise ValueError(f"{key}: invalid crosswalk")
    inventories = {path.stem: read_json(path)["inventory"] for path in (LIB / "clusters").glob("*.json")}
    actual = defaultdict(Counter)
    for atom in catalog.values():
        actual[atom["cluster"]][atom["kind"]] += 1
    for cluster in sorted(inventories.keys() | actual.keys()):
        recorded = inventories.get(cluster)
        if recorded is None or Counter(recorded) != actual[cluster]:
            raise ValueError(f"{cluster}: cluster inventory {recorded} differs from actual {dict(actual[cluster])}")

    if report:
        by_cluster = defaultdict(Counter)
        for atom in catalog.values():
            counts = by_cluster[atom["cluster"]]
            counts["atoms"] += 1
            counts["proofs"] += atom["kind"] == "proof"
            counts["exact"] += "proves" in atom
            counts["legacy"] += "legacy_target" in atom
            counts["requires"] += bool(atom.get("requires"))
            counts["links"] += len(atom.get("relations", []))
        print("| Cluster | Atoms | Proofs | Exact targets | Legacy targets | With stated prerequisites | Reasoned links |")
        print("|---|---:|---:|---:|---:|---:|---:|")
        for cluster, counts in sorted(by_cluster.items()):
            fields = ("atoms", "proofs", "exact", "legacy", "requires", "links")
            print("| " + " | ".join([cluster, *(str(counts[f]) for f in fields)]) + " |")
        print()
    if emit_lean_checks:
        print("import Arche")
        for declaration in sorted({a["lean"]["declaration"] for a in catalog.values()
                                   if a.get("lean", {}).get("path", "").startswith("lean/")}):
            print(f"#check {declaration}")
    else:
        print(f"{len(catalog)} atoms, {len(markers)} source markers, {len(missing)} unresolved citation targets, {len(cited_documents)} cited source documents, {len(cited_occurrences)} cited source occurrences")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--report", action="store_true", help="show atom and proof-target coverage by cluster")
    modes.add_argument("--lean-checks", action="store_true", help="emit Lean checks for curated atom declarations")
    args = parser.parse_args()
    try:
        check(args.lean_checks, args.report)
    except ValueError as error:
        parser.error(str(error))
