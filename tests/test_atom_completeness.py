"""Assessment records, ledger outcomes and the completeness section of the atom report.

Each test plants one fault in a small library and checks the validator names it.
"""
import json

import pytest
import yaml
from jsonschema import ValidationError

import blueprint_candidates
import validate_atoms


def write(path, atom):
    path.write_text(yaml.safe_dump(atom))


def write_json(relative, value):
    target = validate_atoms.LIB / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(value))


def test_prerequisite_assessment_is_accepted(archive):
    path, atom = archive
    write(path, dict(atom, prerequisite_assessment={
        "assessor": "Sol", "reason": "Uses only the group axioms."}))
    validate_atoms.check()


def test_prerequisite_assessment_needs_an_assessor(archive):
    path, atom = archive
    write(path, dict(atom, prerequisite_assessment={"reason": "Uses only the group axioms."}))
    with pytest.raises(ValidationError, match="'assessor' is a required property"):
        validate_atoms.check()


def test_empty_prerequisites_marked_assessed_need_a_reason(archive):
    path, atom = archive
    write(path, dict(atom, prerequisite_assessment={"assessor": "Sol"}))
    with pytest.raises(ValueError, match="test.proposition: no prerequisites, assessed without a reason"):
        validate_atoms.check()


def evidence(value, **fields):
    return {"evidence_assessment": dict(fields, value=value, assessor="Sol")}


def test_evidence_assessment_needs_an_assessor(archive):
    path, atom = archive
    write(path, dict(atom, evidence_assessment={"value": "not-formalised", "reason": "Not yet attempted."}))
    with pytest.raises(ValidationError, match="'assessor' is a required property"):
        validate_atoms.check()


@pytest.mark.parametrize("value", ["not-formalised", "not-machine-checkable"])
def test_absent_evidence_needs_a_reason(archive, value):
    path, atom = archive
    write(path, dict(atom, **evidence(value)))
    with pytest.raises(ValidationError, match="'reason' is a required property"):
        validate_atoms.check()
    write(path, dict(atom, **evidence(value, reason="The claim quantifies over all groups.")))
    validate_atoms.check()


def test_only_a_statement_carries_an_evidence_assessment(archive):
    path, atom = archive
    write_json("clusters/test.json", {"inventory": {"definition": 1}})
    write(path, dict(atom, kind="definition", **evidence("not-formalised", reason="A definition.")))
    with pytest.raises(ValidationError, match="'statement' was expected"):
        validate_atoms.check()


def test_certified_needs_a_linked_lean_declaration(archive, tmp_path, monkeypatch):
    path, atom = archive
    write(path, dict(atom, **evidence("certified")))
    with pytest.raises(ValueError, match="test.proposition: certified without a linked Lean declaration"):
        validate_atoms.check()
    monkeypatch.setattr(validate_atoms, "ROOT", tmp_path)
    (tmp_path / "Test.lean").write_text("theorem test_proposition : True := trivial\n")
    write(path, dict(atom, **evidence("certified"), lean={
        "declaration": "Arche.test_proposition", "path": "Test.lean", "scope": "The whole statement."}))
    validate_atoms.check()


def test_replayed_needs_a_replay_record_naming_the_atom(archive):
    path, atom = archive
    write(path, dict(atom, **evidence("replayed")))
    write_json("evidence/replays/other.json", {"atoms": ["test.another"]})
    with pytest.raises(ValueError, match="test.proposition: replayed without a replay record naming the atom"):
        validate_atoms.check()
    write_json("evidence/replays/test.json", {"atoms": ["test.proposition"]})
    validate_atoms.check()


LESSON = {"lesson.test": {"state": "source-document", "document": "migration/lessons/test.json"}}


def test_resolved_ledger_entry_needs_an_existing_successor(archive):
    resolved = {"state": "resolved", "incoming_atoms": 0, "successors": ["test.proposition"]}
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": resolved}))
    validate_atoms.check()
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": dict(resolved, successors=["test.absent"])}))
    with pytest.raises(ValueError, match="test.item: resolved by a missing atom test.absent"):
        validate_atoms.check()
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": dict(resolved, successors=[])}))
    with pytest.raises(ValueError, match="test.item: resolved without a successor"):
        validate_atoms.check()


def test_recorded_citation_count_must_agree_with_the_atoms(archive):
    path, atom = archive
    write(path, dict(atom, references=["lesson.test", "test.planned"]))
    write_json("migration/pending-references.json", {"test.planned": ["test.proposition"]})
    write_json("migration/target-status.json", dict(LESSON, **{"test.planned": {"state": "planned", "incoming_atoms": 1}}))
    validate_atoms.check()
    write_json("migration/target-status.json", dict(LESSON, **{"test.planned": {"state": "planned", "incoming_atoms": 3}}))
    with pytest.raises(ValueError, match="test.planned: 3 citing atoms recorded, 1 in the catalogue"):
        validate_atoms.check()


def test_decided_technique_proposal_names_its_outcome(archive):
    proposal = {"proposal": {"id": "tech.test"}}
    write_json("migration/technique-proposals.json", [proposal, dict(proposal, outcome={"state": "declined", "reason": "One use."})])
    validate_atoms.check()
    write_json("migration/technique-proposals.json", [dict(proposal, outcome={"state": "accepted", "atom": "test.proposition"})])
    with pytest.raises(ValueError, match="tech.test: invalid technique proposal outcome"):
        validate_atoms.check()


@pytest.fixture
def blueprint(archive, monkeypatch):
    """A blueprint naming one live atom and three items that have no atom."""
    monkeypatch.setattr(blueprint_candidates, "LIBRARY", validate_atoms.LIB)
    directory = validate_atoms.LIB / "migration/source/blueprint"
    directory.mkdir(parents=True)
    anchors = [{"id": key, "gist": "Planned."} for key in ("test.proposition", "test.recorded", "test.unlisted")]
    (directory / "clusters.yaml").write_text(yaml.safe_dump(
        {"clusters": [{"id": "grp.test", "directory": "test", "anchors": anchors}]}))
    (directory / "grp.test.yaml").write_text(yaml.safe_dump({"route": [{"slug": "first", "proofs": [
        {"of": "test.proposition", "slug": "proof-direct", "idea": "Planned."}]}]}))
    write_json("migration/target-status.json", dict(LESSON, **{"test.recorded": {"state": "planned", "incoming_atoms": 0}}))


def test_candidate_tool_prints_only_items_without_a_ledger_outcome(blueprint):
    printed = [row[3] for row in blueprint_candidates.candidates(None)]
    assert printed == ["test.unlisted", "test.proposition.proof-direct"]
