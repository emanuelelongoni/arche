"""Archived document IDs resolve citations without becoming mathematical targets."""
import json
from pathlib import Path
import sys

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import validate_atoms


def test_archived_citation(archive, capsys):
    validate_atoms.check()
    assert "0 unresolved citation targets, 1 cited source documents" in capsys.readouterr().out


def test_archived_document_cannot_gate_an_atom(archive):
    path, atom = archive
    atom["requires"] = [{"atom": "lesson.test", "capability": "read", "reason": "Test."}]
    path.write_text(yaml.safe_dump(atom))
    with pytest.raises(ValueError, match="invalid required atom"):
        validate_atoms.check()


def test_circular_prerequisites_identify_the_atoms(archive):
    path, atom = archive
    ids = ["test.proposition", "test.lemma", "test.definition"]
    for key, predecessor in zip(ids, ids[1:] + ids[:1]):
        node = dict(atom, id=key, requires=[
            {"atom": predecessor, "capability": "read", "reason": "Required for this argument."}
        ])
        path.with_name(key + ".yaml").write_text(yaml.safe_dump(node))
    with pytest.raises(ValueError, match="Circular prerequisites") as error:
        validate_atoms.check()
    assert all(key in str(error.value) for key in ids)


def test_comparison_links_may_be_reciprocal(archive):
    path, atom = archive
    (validate_atoms.LIB / "clusters/test.json").write_text(json.dumps({"inventory": {"statement": 2}}))
    for key, other in [("test.proposition", "test.lemma"), ("test.lemma", "test.proposition")]:
        node = dict(atom, id=key, relations=[
            {"relation": "same-idea-as", "target": other, "reason": "Both use the same argument."}
        ])
        path.with_name(key + ".yaml").write_text(yaml.safe_dump(node))
    validate_atoms.check()


def test_inventory_detects_a_stale_kind_count(archive):
    path, atom = archive
    path.write_text(yaml.safe_dump(dict(atom, kind="explanation")))
    with pytest.raises(ValueError, match="test: cluster inventory"):
        validate_atoms.check()


@pytest.mark.parametrize("key, fault", [
    # A second copy of a top-level field, as a scripted rewrite of `steps` left behind.
    ("steps", "steps:\n- id: stale\n  output: The argument before the rewrite.\n"
              "steps:\n- id: only\n  output: The argument.\n"),
    # A repeated key inside a nested mapping.
    ("output", "steps:\n- id: only\n  output: First wording.\n  output: The argument.\n"),
])
def test_duplicated_mapping_key_is_rejected(archive, key, fault):
    path, atom = archive
    path.write_text(yaml.safe_dump(atom) + "steps:\n- id: only\n  output: The argument.\n")
    validate_atoms.check()
    path.write_text(yaml.safe_dump(atom) + fault)
    with pytest.raises(ValueError, match=f"test.proposition.yaml: duplicated key '{key}'"):
        validate_atoms.check()
