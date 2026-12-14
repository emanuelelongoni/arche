"""Validate the public atom catalogue, migration crosswalk and unresolved citation ledger."""
import argparse
import hashlib
import json
import re
from collections import Counter, defaultdict
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator

import blueprint_candidates

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"
SCHEMA = ROOT / "schema/atom.schema.json"


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


class UniqueKeyLoader(getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
    """A safe YAML loader that refuses a mapping with a repeated key.

    PyYAML keeps the last copy of a repeated key without complaint, so a rewrite that
    leaves the old field beside the new one would otherwise pass unnoticed.
    """

    def construct_mapping(self, node, deep=False):
        seen = set()
        for key_node, _ in node.value:
            if key_node.tag == "tag:yaml.org,2002:merge":
                continue
            key = self.construct_object(key_node, deep=True)
            if key in seen:
                raise yaml.constructor.ConstructorError(
                    None, None, f"duplicated key {key!r}", key_node.start_mark)
            seen.add(key)
        return super().construct_mapping(node, deep)


def read_atom(path):
    """Load one atom file, rejecting a duplicated mapping key at any level."""
    try:
        return yaml.load(path.read_text(encoding="utf-8"), Loader=UniqueKeyLoader)
    except yaml.constructor.ConstructorError as error:
        if not str(error.problem).startswith("duplicated key"):
            raise
        raise ValueError(f"{path}: {error.problem} at line {error.problem_mark.line + 1}") from error


def replay_atoms(path):
    """The atoms a replay record names."""
    record = read_json(path)
    if "atoms" not in record:
        raise ValueError(f"{path.relative_to(LIB).as_posix()}: replay record without atoms")
    label = path.relative_to(LIB).as_posix()
    if not isinstance(record["atoms"], list) or not record["atoms"] or not all(
            isinstance(atom, str) and atom for atom in record["atoms"]):
        raise ValueError(f"{label}: expected a nonempty list of atom IDs")
    if record.get("executed") is not True or any(
            type(record.get(k)) is not int or record[k] != 0 for k in ("exit", "failures")):
        raise ValueError(f"{label}: no successful replay recorded")
    if not isinstance(record.get("path"), str):
        raise ValueError(f"{label}: missing replay script path")
    script = LIB.parent / record["path"]
    if script.parent != path.parent or not script.is_file():
        raise ValueError(f"{label}: missing replay script in {path.parent.name}")
    if hashlib.sha256(script.read_bytes()).hexdigest() != record.get("sha256"):
        raise ValueError(f"{label}: replay script checksum differs from the recorded run")
    return record["atoms"]


# Kinds whose prerequisites are assessed. Objects, representations, constructions
# and explanations are not counted.
ASSESSED_KINDS = ("definition", "statement", "proof", "example", "witness", "refuted-claim",
                  "problem", "solution", "comparison", "technique")
COMPLETENESS = (
    ("planned", "Planned targets"),
    ("names", "Unresolved names"),
    ("citations", "References to them"),
    ("blueprint", "Blueprint items without a ledger outcome"),
    ("prerequisites", "Atoms without a prerequisite assessment"),
    ("evidence", "Statements without an evidence assessment"),
    ("certified", "Certified"),
    ("replayed", "Replayed"),
    ("not-formalised", "Not formalised"),
    ("not-machine-checkable", "Not machine-checkable"),
    ("uncertified-proofs", "Proofs without a Lean certificate"),
    ("minimality", "Counterexamples with minimality undecided"),
    ("technique-links", "Unresolved technique links"),
    ("proposals", "Open technique proposals"),
)
UNASSIGNED = "(no cluster)"
AUDIT_OUTCOMES = ("replayed", "certified", "not-machine-checkable")
LEDGER_STATES = ("resolved", "planned", "not-a-target", "split-source", "source-document",
                 "source-reference-only")


def audit_units(catalog, crosswalk, source_clusters):
    """Check the outcomes recorded for source units the computer algebra audit left unchecked.

    Returns, per cluster, the number the audit left unchecked, the number still without
    an outcome, and the atoms with each outcome.
    """
    path = LIB / "evidence/audit-units.json"
    ledger = read_json(path) if path.is_file() else {"unchecked": {}, "units": {}}
    counts = defaultdict(Counter)
    for cluster, unchecked in ledger["unchecked"].items():
        counts[cluster]["unchecked"] = counts[cluster]["open"] = unchecked
    for unit, record in ledger["units"].items():
        if unit not in crosswalk or set(record["atoms"]) != set(crosswalk[unit]):
            raise ValueError(f"{unit}: the audit ledger and the crosswalk name different atoms")
        if unit in source_clusters and record["cluster"] != source_clusters[unit]:
            raise ValueError(f"{unit}: audit unit belongs to {source_clusters[unit]}")
        row = counts[record["cluster"]]
        row["open"] -= 1
        for key, entry in record["atoms"].items():
            outcome = entry.get("outcome")
            if outcome not in AUDIT_OUTCOMES:
                raise ValueError(f"{unit}: {key} has the unknown outcome {outcome}")
            row[outcome] += 1
            if outcome != "certified" and not entry.get("assessor"):
                raise ValueError(f"{unit}: {key} has no assessor")
            if outcome == "not-machine-checkable" and not entry.get("reason"):
                raise ValueError(f"{unit}: {key} is not machine-checkable without a reason")
            if outcome == "certified" and catalog[key].get("evidence_assessment", {}).get("value") != "certified":
                raise ValueError(f"{unit}: {key} has no certified evidence assessment")
            if outcome == "replayed":
                if not entry.get("cases"):
                    raise ValueError(f"{unit}: {key} is replayed without its finite cases")
                if not entry.get("replay"):
                    raise ValueError(f"{unit}: {key} is replayed without naming its replay record")
                replay = LIB.parent / entry["replay"]
                if (replay.parent != LIB / "evidence/replays" or not replay.is_file()
                        or key not in replay_atoms(replay)):
                    raise ValueError(f"{unit}: no replay record {entry['replay']} names {key}")
    for cluster, row in counts.items():
        if row["open"] < 0:
            raise ValueError(f"{cluster}: {row['unchecked'] - row['open']} audit units recorded, "
                             f"{row['unchecked']} left unchecked by the audit")
    return counts


def undecided_minimality(body):
    """Count finite rows of a counterexample index whose least-order cell is a bare dash."""
    count, column = 0, None
    for line in body.splitlines():
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")] if line.startswith("|") else []
        if "Least order or scope" in cells:
            column, order = cells.index("Least order or scope"), cells.index("Order")
        elif not cells:
            column = None
        elif column is not None and len(cells) > column and set(cells[0]) - set("-: "):
            count += cells[column] in {"—", "-", ""} and cells[order] != "Infinite"
    return count


def completeness(catalog, status, missing, pending_techniques, proposals):
    """Count what is still open, by cluster, from the atoms and ledgers alone."""
    directories = {path.stem: read_json(path).get("id", path.stem) for path in (LIB / "clusters").glob("*.json")}

    def cluster_of(name):
        for directory, cluster_id in directories.items():
            if f".{cluster_id}." in f".{name}.":
                return directory
        return UNASSIGNED

    counts, kinds = defaultdict(Counter), defaultdict(Counter)
    for name, target in status.items():
        counts[cluster_of(name)]["planned"] += target["state"] == "planned"
    for name, citing in missing.items():
        counts[cluster_of(name)]["names"] += 1
        counts[cluster_of(name)]["citations"] += len(citing)
    for cluster_id, *_ in blueprint_candidates.candidates(catalogue=catalog.keys(), library=LIB):
        counts[cluster_of(cluster_id)]["blueprint"] += 1
    for atom in catalog.values():
        row = counts[atom["cluster"]]
        if atom["kind"] in ASSESSED_KINDS and "prerequisite_assessment" not in atom:
            row["prerequisites"] += 1
            kinds[atom["cluster"]][atom["kind"]] += 1
        if atom["kind"] == "statement":
            row[atom.get("evidence_assessment", {}).get("value", "evidence")] += 1
        if atom["kind"] == "proof" and atom.get("lean", {"partial": True}).get("partial"):
            row["uncertified-proofs"] += 1
        if "Least order or scope" in atom["body"]:
            row["minimality"] += undecided_minimality(atom["body"])
    for technique, _, _ in pending_techniques:
        counts[catalog[technique]["cluster"]]["technique-links"] += 1
    for record in proposals:
        if "outcome" not in record:
            parts = Path(record.get("source", "")).parts
            counts[next((part for part in parts if part in directories), UNASSIGNED)]["proposals"] += 1
    return counts, kinds


def print_completeness(counts, kinds, audit):
    def table(rows, fields, headings):
        print("| " + " | ".join(["Cluster", *headings]) + " |")
        print("|---" + "|---:" * len(fields) + "|")
        total = Counter()
        for cluster in sorted(rows, key=lambda name: (name == UNASSIGNED, name)):
            if cluster != UNASSIGNED or any(rows[cluster][f] for f in fields):
                print("| " + " | ".join([cluster, *(str(rows[cluster][f]) for f in fields)]) + " |")
            total.update(rows[cluster])
        print("| " + " | ".join(["Total", *(str(total[f]) for f in fields)]) + " |")
        print()

    print("## Completeness")
    print()
    print("Computed from the atoms and ledgers. The content is complete when every count except")
    print("the four evidence values (Certified to Not machine-checkable) is zero.")
    print()
    table(counts, [field for field, _ in COMPLETENESS], [heading for _, heading in COMPLETENESS])
    print("Atoms without a prerequisite assessment, by kind:")
    print()
    table({cluster: kinds[cluster] for cluster in counts}, ASSESSED_KINDS, ASSESSED_KINDS)
    print("Source units the December computer algebra audit left without a check, and the atoms of")
    print("the units that now have an outcome:")
    print()
    table(audit, ["unchecked", "open", *AUDIT_OUTCOMES],
          ["Units left unchecked", "Units without an outcome", "Atoms replayed", "Atoms certified",
           "Atoms not machine-checkable"])


def check(emit_lean_checks=False, report=False):
    validator = Draft202012Validator(read_json(SCHEMA))
    catalog = {}
    for path in sorted((LIB / "atoms").glob("*/*.yaml")):
        atom = read_atom(path)
        validator.validate(atom)
        key = atom["id"]
        if key in catalog or path.stem != key or atom["cluster"] != path.parent.name:
            raise ValueError(f"{path}: inconsistent or duplicate identity")
        catalog[key] = atom

    # Source-document mentions can resolve through the archive. Every mathematical
    # edge above or below still resolves exclusively through the live atom catalogue.
    documents = {}
    markers = set()
    source_clusters = {}
    for path in (LIB / "migration/lessons").rglob("*.json"):
        record = read_json(path)
        doc_id = record["frontmatter"]["id"]
        if doc_id in documents or doc_id in catalog:
            raise ValueError(f"{path}: ambiguous source document ID {doc_id}")
        documents[doc_id] = path.relative_to(LIB).as_posix()
        markers.update(record["units"])
        # An atom can move to another cluster. The audit counts its source lesson.
        lesson = path.relative_to(LIB / "migration/lessons")
        if len(lesson.parts) > 1:
            source_clusters.update(dict.fromkeys(record["units"], lesson.parent.name))

    status = read_json(LIB / "migration/target-status.json")
    for doc_id, target in status.items():
        if target["state"] == "source-document" and documents.get(doc_id) != target["document"]:
            raise ValueError(f"{doc_id}: invalid archived document location")
    replayed = {key for path in (LIB / "evidence/replays").glob("*.json") for key in replay_atoms(path)}
    cited_documents = set()
    missing = defaultdict(set)
    for key, atom in catalog.items():
        for field, targets in (("proves", {"statement"}), ("solves", {"problem"}),
                               ("refutes", {"refuted-claim"}), ("object", {"object"}),
                               ("about", {"object"})):
            if field in atom and catalog[atom[field]]["kind"] not in targets:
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
            elif ref not in catalog:
                missing[ref].add(key)
        assessment = atom.get("prerequisite_assessment")
        if assessment and not atom.get("requires") and "reason" not in assessment:
            raise ValueError(f"{key}: no prerequisites, assessed without a reason")
        evidence = atom.get("evidence_assessment", {}).get("value")
        if evidence == "certified" and "lean" not in atom:
            raise ValueError(f"{key}: certified without a linked Lean declaration")
        if evidence == "certified" and atom["lean"].get("partial"):
            raise ValueError(f"{key}: certified by a partial Lean certificate")
        if evidence == "replayed" and key not in replayed:
            raise ValueError(f"{key}: replayed without a replay record naming the atom")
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

    prerequisites = {key: [edge["atom"] for edge in atom.get("requires", [])]
                     for key, atom in catalog.items() if atom.get("requires")}
    try:
        TopologicalSorter(prerequisites).prepare()
    except CycleError as error:
        cycle = " -> ".join(error.args[1])
        raise ValueError(f"Circular prerequisites: {cycle}") from error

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

    # A decision records what became of a link that was once pending: tied to a proof step,
    # replaced by the atom that holds the mathematics, or removed with a reason.
    decisions_path = LIB / "migration/technique-link-decisions.json"
    for record in read_json(decisions_path) if decisions_path.is_file() else []:
        link = (record["technique"], record["field"], record["source_target"])
        decision = record.get("decision", {})
        state, target = decision.get("state"), decision.get("atom")
        edge = (link[0], "catalogue-instance", target)
        if link in pending_techniques or not decision.get("reason") or not (
            state == "removed" and target is None
            or state == "replaced" and edge in technique_edges
            or state == "step" and edge in technique_edges and any(
                step["id"] == decision.get("step") and step.get("technique") == link[0]
                for step in catalog[target].get("steps", []))
        ):
            raise ValueError(f"{link[0]} -> {link[2]}: invalid technique link decision")

    ledger = read_json(LIB / "migration/pending-references.json")
    if dict(missing) != {key: set(values) for key, values in ledger.items()}:
        raise ValueError("Unresolved citation ledger differs from atom references")
    for name, target in status.items():
        if target["state"] not in LEDGER_STATES:
            raise ValueError(f"{name}: unknown ledger state {target['state']}")
        if target["state"] == "not-a-target" and not (target.get("reason") and target.get("successors")):
            raise ValueError(f"{name}: not a target without a reason and a successor")
        if target["state"] == "resolved" and not target.get("successors"):
            raise ValueError(f"{name}: resolved without a successor")
        for successor in target.get("successors", []):
            if successor not in catalog:
                raise ValueError(f"{name}: {target['state']} by a missing atom {successor}")
        if target["state"] == "planned" and "incoming_atoms" not in target:
            raise ValueError(f"{name}: planned without incoming_atoms")
        if target["state"] == "planned" and target["incoming_atoms"] != len(missing.get(name, ())):
            raise ValueError(f"{name}: {target['incoming_atoms']} citing atoms recorded, "
                             f"{len(missing.get(name, ()))} in the catalogue")
    proposals_path = LIB / "migration/technique-proposals.json"
    proposals = read_json(proposals_path) if proposals_path.is_file() else []
    for record in proposals:
        outcome = record.get("outcome")
        if outcome is not None and not (
            outcome.get("state") == "declined" and outcome.get("reason")
            or outcome.get("state") == "accepted" and catalog.get(outcome.get("atom"), {}).get("kind") == "technique"
        ):
            raise ValueError(f"{record['proposal']['id']}: invalid technique proposal outcome")
    crosswalk = read_json(LIB / "migration/crosswalk.json")
    if markers != crosswalk.keys():
        raise ValueError("Source marker inventory differs from the crosswalk")
    for key, ids in crosswalk.items():
        if not ids or any(i not in catalog for i in ids):
            raise ValueError(f"{key}: invalid crosswalk")
    audit = audit_units(catalog, crosswalk, source_clusters)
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
        print_completeness(*completeness(catalog, status, missing, pending_techniques, proposals), audit)
    if emit_lean_checks:
        print("import Arche")
        for declaration in sorted({a["lean"]["declaration"] for a in catalog.values() if "lean" in a}):
            print(f"#check {declaration}")
    else:
        print(f"{len(catalog)} atoms, {len(markers)} source markers, {len(missing)} unresolved citation targets, {len(cited_documents)} cited source documents")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--report", action="store_true", help="show coverage and completeness counts by cluster")
    modes.add_argument("--lean-checks", action="store_true", help="emit Lean checks for curated atom declarations")
    args = parser.parse_args()
    check(args.lean_checks, args.report)
