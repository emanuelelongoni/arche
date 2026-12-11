"""Validate the public atom catalogue, migration crosswalk and unresolved citation ledger."""
import json
from collections import defaultdict
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check():
    validator = Draft202012Validator(read_json(ROOT / "schema/atom.schema.json"))
    catalog = {}
    for path in sorted((LIB / "atoms").glob("*/*.yaml")):
        atom = yaml.load(path.read_text(encoding="utf-8"), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        validator.validate(atom)
        key = atom["id"]
        if key in catalog or path.stem != key or atom["cluster"] != path.parent.name:
            raise ValueError(f"{path}: inconsistent or duplicate identity")
        catalog[key] = atom

    missing = defaultdict(set)
    for key, atom in catalog.items():
        for field, targets in (("proves", {"statement"}), ("solves", {"problem"}),
                               ("refutes", {"refuted-claim"}), ("object", {"object"})):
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
            if ref not in catalog:
                missing[ref].add(key)
        link = atom.get("lean")
        if link:
            qualified = link["declaration"]
            path = ROOT / link["path"]
            if qualified.rsplit(".", 1)[-1] not in path.read_text():
                raise ValueError(f"{key}: missing certificate declaration {qualified}")

        preceding = set()
        for step in atom.get("steps", []):
            if step["id"] in preceding or not set(step.get("after", [])) <= preceding:
                raise ValueError(f"{key}: invalid local proof step")
            if "technique" in step and catalog[step["technique"]]["kind"] != "technique":
                raise ValueError(f"{key}: invalid technique occurrence")
            preceding.add(step["id"])

    for relation in read_json(LIB / "relations.json"):
        if not relation["reason"] or any(relation[side] not in catalog for side in ("source", "target")):
            raise ValueError(f"Unresolved relation {relation}")
    ledger = read_json(LIB / "migration/pending-references.json")
    if dict(missing) != {key: set(values) for key, values in ledger.items()}:
        raise ValueError("Unresolved citation ledger differs from atom references")
    crosswalk = read_json(LIB / "migration/crosswalk.json")
    markers = set()
    for path in (LIB / "migration/lessons").rglob("*.json"):
        markers.update(read_json(path)["units"])
    if markers != crosswalk.keys():
        raise ValueError("Source marker inventory differs from the crosswalk")
    for key, ids in crosswalk.items():
        if not ids or any(i not in catalog for i in ids):
            raise ValueError(f"{key}: invalid crosswalk")
    print(f"{len(catalog)} atoms, {len(markers)} source markers, {len(missing)} unresolved citation targets")


if __name__ == "__main__":
    check()
