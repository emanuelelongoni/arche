"""Assessment records, ledger outcomes and the completeness section of the atom report.

Each test plants one fault in a small library and checks the validator names it.
"""
import hashlib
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


def replay_record(**changes):
    script = validate_atoms.LIB / "evidence/replays/test.py"
    script.parent.mkdir(parents=True, exist_ok=True)
    script.write_text("print(1)\n")
    record = dict(path="library/evidence/replays/test.py",
                  sha256=hashlib.sha256(script.read_bytes()).hexdigest(),
                  executed=True, exit=0, failures=0, atoms=["test.proposition"])
    return {**record, **changes}


@pytest.mark.parametrize("change", [{"executed": False}, {"exit": 1}, {"failures": 1},
                                    {"sha256": "stale"}, {"path": "library/evidence/replays/missing.py"},
                                    {"exit": False}, {"failures": False}, {"path": None},
                                    {"atoms": "test.proposition"}])
def test_unsuccessful_or_stale_replay_cannot_supply_evidence(archive, change):
    path, atom = archive
    write(path, dict(atom, **evidence("replayed")))
    write_json("evidence/replays/test.json", replay_record(**change))
    with pytest.raises(ValueError, match="evidence/replays/test.json"):
        validate_atoms.check()


def test_unknown_empty_unit_cannot_reduce_the_audit_backlog(archive):
    write_json("evidence/audit-units.json", {
        "unchecked": {"test": 1}, "units": {"unknown": {"cluster": "test", "atoms": {}}}})
    with pytest.raises(ValueError, match="unknown: the audit ledger"):
        validate_atoms.check()


def test_replayed_needs_a_replay_record_naming_the_atom(archive):
    path, atom = archive
    write(path, dict(atom, **evidence("replayed")))
    write_json("evidence/replays/other.json", replay_record(atoms=["test.another"]))
    with pytest.raises(ValueError, match="test.proposition: replayed without a replay record naming the atom"):
        validate_atoms.check()
    write_json("evidence/replays/test.json", replay_record())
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


def test_ledger_state_must_be_a_known_one(archive):
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": {"state": "postponed"}}))
    with pytest.raises(ValueError, match="test.item: unknown ledger state postponed"):
        validate_atoms.check()


def test_item_that_is_not_a_target_needs_a_reason_and_a_successor(archive):
    entry = {"state": "not-a-target", "reason": "Superseded by the successor.", "successors": ["test.proposition"]}
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": entry}))
    validate_atoms.check()
    for fault in ({"reason": ""}, {"successors": []}):
        write_json("migration/target-status.json", dict(LESSON, **{"test.item": dict(entry, **fault)}))
        with pytest.raises(ValueError, match="test.item: not a target without a reason and a successor"):
            validate_atoms.check()
    del entry["reason"]
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": entry}))
    with pytest.raises(ValueError, match="test.item: not a target without a reason and a successor"):
        validate_atoms.check()


@pytest.mark.parametrize("state", ["planned", "split-source", "not-a-target"])
def test_successor_of_an_unresolved_ledger_entry_must_exist(archive, state):
    entry = {"state": state, "incoming_atoms": 0, "reason": "Superseded.", "successors": ["test.absent"]}
    write_json("migration/target-status.json", dict(LESSON, **{"test.item": entry}))
    with pytest.raises(ValueError, match=f"test.item: {state} by a missing atom test.absent"):
        validate_atoms.check()


def test_planned_ledger_entry_records_its_citation_count(archive):
    write_json("migration/target-status.json", dict(LESSON, **{"test.planned": {"state": "planned"}}))
    with pytest.raises(ValueError, match="test.planned: planned without incoming_atoms"):
        validate_atoms.check()


def test_replay_record_lists_its_atoms(archive):
    write_json("evidence/replays/empty.json", {"script": "check.sage"})
    with pytest.raises(ValueError, match="evidence/replays/empty.json: replay record without atoms"):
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


def test_technique_link_decision_must_match_the_atoms(archive):
    path, atom = archive
    technique = dict(atom, id="test.technique", kind="technique", details={"instances": ["test.proof"]},
                     relations=[{"relation": "catalogue-instance", "target": "test.proof", "reason": "Step move."}])
    proof = dict(atom, id="test.proof", kind="proof", proves="test.proposition",
                 steps=[{"id": "move", "output": "Done.", "technique": "test.technique"}])
    write(path.with_name("test.technique.yaml"), technique)
    write(path.with_name("test.proof.yaml"), proof)
    write_json("clusters/test.json", {"inventory": {"statement": 1, "technique": 1, "proof": 1}})
    link = {"technique": "test.technique", "field": "instances", "source_target": "test.gone"}

    def decide(**decision):
        write_json("migration/technique-link-decisions.json", [dict(link, decision=decision)])

    decide(state="step", atom="test.proof", step="move", reason="The move is the step.")
    validate_atoms.check()
    decide(state="replaced", atom="test.proof", reason="The successor of the split name.")
    validate_atoms.check()
    decide(state="removed", reason="The nominated theorem is not written.")
    validate_atoms.check()
    for decision in (
        dict(state="step", atom="test.proof", step="absent", reason="No such step."),
        dict(state="replaced", atom="test.proposition", reason="Not a catalogue instance."),
        dict(state="removed"),
        dict(state="postponed", reason="Not a decision."),
    ):
        decide(**decision)
        with pytest.raises(ValueError, match="test.technique -> test.gone: invalid technique link decision"):
            validate_atoms.check()


def test_decided_technique_link_is_no_longer_pending(archive):
    path, atom = archive
    write(path.with_name("test.technique.yaml"),
          dict(atom, id="test.technique", kind="technique", details={"instances": ["test.gone"]}))
    write_json("clusters/test.json", {"inventory": {"statement": 1, "technique": 1}})
    link = {"technique": "test.technique", "field": "instances", "source_target": "test.gone"}
    write_json("migration/pending-technique-links.json", [link])
    write_json("migration/technique-link-decisions.json", [dict(link, decision={"state": "removed", "reason": "Unwritten."})])
    with pytest.raises(ValueError, match="test.technique -> test.gone: invalid technique link decision"):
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


def test_candidate_tool_takes_an_empty_catalogue_as_given(blueprint):
    # The atom test.proposition is on disk, but the catalogue passed in is empty.
    printed = [row[3] for row in blueprint_candidates.candidates(None, catalogue=[])]
    assert printed == ["test.proposition", "test.unlisted", "test.proposition.proof-direct"]


CATALOGUE = """\
| Failed claim and its witness | Exhibit | Order | Least order or scope |
|---|---|---|---|
| Undecided. [[test.a.witness]] | $S_3$ | 6 | — |
| Proved. [[test.b.witness]] | $S_3$ | 6 | Least finite order, by [[test.proposition]]. |
| Marked open. [[test.c.witness]] | $D_4$ | 8 and family | Open: no lower-bound argument is recorded. |
| Infinite. [[test.d.witness]] | $\\\\mathbb Q$ | Infinite | — |
"""


def test_report_counts_what_is_incomplete(archive, blueprint, capsys):
    path, atom = archive
    for key, fields in {
        "test.proposition": {"references": ["lesson.test", "test.planned"]},
        "test.second": {"prerequisite_assessment": {"assessor": "Sol", "reason": "Group axioms only."},
                        **evidence("not-formalised", reason="Not attempted.")},
        "test.problem": {"kind": "problem"},
        "test.catalogue": {"kind": "definition", "body": CATALOGUE},
        "test.technique": {"kind": "technique", "details": {"instances": ["test.gone"]}},
        "test.object": {"kind": "object"},
    }.items():
        write(path.with_name(key + ".yaml"), dict(atom, id=key, **fields))
    write_json("clusters/test.json", {"id": "test", "inventory": {
        "statement": 2, "problem": 1, "definition": 1, "technique": 1, "object": 1}})
    write_json("migration/pending-references.json", {"test.planned": ["test.proposition"]})
    write_json("migration/target-status.json", dict(LESSON, **{"test.planned": {"state": "planned", "incoming_atoms": 1}}))
    write_json("migration/pending-technique-links.json", [
        {"technique": "test.technique", "field": "instances", "source_target": "test.gone"}])
    proposal = {"source": "lessons/groups/test/proposals.yaml", "proposal": {"id": "tech.test"}}
    write_json("migration/technique-proposals.json", [
        proposal, dict(proposal, outcome={"state": "declined", "reason": "One use."})])

    validate_atoms.check(report=True)

    section = capsys.readouterr().out.split("## Completeness")[1].splitlines()
    assert section.count("| test | 1 | 1 | 1 | 3 | 4 | 1 | 0 | 0 | 1 | 0 | 0 | 1 | 1 | 1 |") == 1
    assert section.count("| Total | 1 | 1 | 1 | 3 | 4 | 1 | 0 | 0 | 1 | 0 | 0 | 1 | 1 | 1 |") == 1
    assert section.count("| test | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 |") == 1
    assert section.count("| Total | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 |") == 1


def test_report_counts_proofs_without_a_lean_certificate(archive, tmp_path, monkeypatch, capsys):
    path, atom = archive
    monkeypatch.setattr(validate_atoms, "ROOT", tmp_path)
    (tmp_path / "Test.lean").write_text("theorem certified_proof : True := trivial\n")
    link = {"declaration": "Arche.certified_proof", "path": "Test.lean", "scope": "Every step."}
    proof = dict(atom, kind="proof", proves="test.proposition")
    for key, fields in {
        "test.proof-certified": dict(proof, lean=link),
        "test.proof-first": proof,
        "test.proof-second": proof,
        # Only a proof is counted: the statement's link is not the proof's, and the
        # other kinds that argue or exhibit are outside the rule.
        "test.proposition": dict(atom, lean=link),
        "test.comparison": dict(atom, kind="comparison", compares=["test.proof-first", "test.proof-second"]),
        "test.problem": dict(atom, kind="problem"),
        "test.solution": dict(atom, kind="solution", solves="test.problem"),
        "test.claim": dict(atom, kind="refuted-claim"),
        "test.witness": dict(atom, kind="witness", refutes="test.claim"),
    }.items():
        write(path.with_name(key + ".yaml"), dict(fields, id=key))
    other = path.parent.parent / "other" / "other.proof.yaml"
    other.parent.mkdir()
    write(other, dict(proof, id="other.proof", cluster="other"))
    write_json("clusters/test.json", {"id": "test", "inventory": {
        "statement": 1, "proof": 3, "comparison": 1, "problem": 1, "solution": 1, "refuted-claim": 1, "witness": 1}})
    write_json("clusters/other.json", {"id": "other", "inventory": {"proof": 1}})

    validate_atoms.check(report=True)

    table = [[cell.strip() for cell in line.strip("|").split("|")]
             for line in capsys.readouterr().out.split("## Completeness")[1].split("\n\n")[2].splitlines()]
    column = table[0].index("Proofs without a Lean certificate")
    assert {row[0]: row[column] for row in table[2:]} == {"other": "1", "test": "2", "Total": "3"}


def test_partial_certificate_does_not_certify(archive, tmp_path, monkeypatch, capsys):
    path, atom = archive
    monkeypatch.setattr(validate_atoms, "ROOT", tmp_path)
    (tmp_path / "Test.lean").write_text("theorem first_steps : True := trivial\n")
    link = {"declaration": "Arche.first_steps", "path": "Test.lean", "scope": "Steps one and two only.", "partial": True}
    write(path.with_name("test.proof.yaml"), dict(atom, id="test.proof", kind="proof", proves="test.proposition", lean=link))
    write_json("clusters/test.json", {"id": "test", "inventory": {"statement": 1, "proof": 1}})

    validate_atoms.check(report=True)

    table = [[cell.strip() for cell in line.strip("|").split("|")]
             for line in capsys.readouterr().out.split("## Completeness")[1].split("\n\n")[2].splitlines()]
    assert dict(zip(table[0], table[2]))["Proofs without a Lean certificate"] == "1"

    write(path, dict(atom, **evidence("certified"), lean=link))
    with pytest.raises(ValueError, match="test.proposition: certified by a partial Lean certificate"):
        validate_atoms.check()
    write(path, dict(atom, **evidence("certified"), lean=dict(link, partial="yes")))
    with pytest.raises(ValidationError, match="'yes' is not of type 'boolean'"):
        validate_atoms.check()


def audit_ledger(outcome, unit="test.unit", unchecked=3):
    return {"unchecked": {"test": unchecked},
            "units": {unit: {"cluster": "test", "atoms": {"test.proposition": outcome}}}}


def test_audit_counts_the_source_lesson_even_after_an_atom_moves(archive):
    write_json("migration/lessons/groups/original/source.json",
               {"frontmatter": {"id": "lesson.original"}, "units": ["test.unit"]})
    write_json("migration/crosswalk.json", {"test.unit": ["test.proposition"]})
    ledger = audit_ledger({"outcome": "not-machine-checkable", "assessor": "Astra",
                           "reason": "A definition."})
    ledger["unchecked"]["original"] = 1
    write_json("evidence/audit-units.json", ledger)
    with pytest.raises(ValueError, match="test.unit: audit unit belongs to original"):
        validate_atoms.check()
    ledger["units"]["test.unit"]["cluster"] = "original"
    write_json("evidence/audit-units.json", ledger)
    validate_atoms.check()


def test_audit_unit_outcome_must_match_the_atoms(archive):
    write_json("migration/lessons/test.json", {"frontmatter": {"id": "lesson.test"}, "units": ["test.unit"]})
    write_json("migration/crosswalk.json", {"test.unit": ["test.proposition"]})
    reason = {"outcome": "not-machine-checkable", "assessor": "Astra", "reason": "A definition that asserts nothing."}
    replay = {"outcome": "replayed", "assessor": "Astra", "replay": "library/evidence/replays/test.json", "cases": "S_3 with k = 5."}

    for outcome, message in [
        ({"outcome": "not-machine-checkable", "assessor": "Astra"},
         "test.unit: test.proposition is not machine-checkable without a reason"),
        ({"outcome": "not-machine-checkable", "reason": "A definition."}, "test.unit: test.proposition has no assessor"),
        (replay, "test.unit: no replay record library/evidence/replays/test.json names test.proposition"),
        (dict(replay, cases=""), "test.unit: test.proposition is replayed without its finite cases"),
        ({"outcome": "replayed", "assessor": "Astra", "cases": "S_3 with k = 5."},
         "test.unit: test.proposition is replayed without naming its replay record"),
        ({"outcome": "certified"}, "test.unit: test.proposition has no certified evidence assessment"),
        ({"outcome": "checked"}, "test.unit: test.proposition has the unknown outcome checked"),
    ]:
        write_json("evidence/audit-units.json", audit_ledger(outcome))
        with pytest.raises(ValueError, match=message):
            validate_atoms.check()

    write_json("evidence/audit-units.json", audit_ledger(reason, unit="test.other"))
    with pytest.raises(ValueError, match="test.other: the audit ledger and the crosswalk name different atoms"):
        validate_atoms.check()
    write_json("evidence/audit-units.json", audit_ledger(reason, unchecked=0))
    with pytest.raises(ValueError, match="test: 1 audit units recorded, 0 left unchecked by the audit"):
        validate_atoms.check()

    write_json("evidence/replays/test.json", replay_record())
    for outcome in (reason, replay):
        write_json("evidence/audit-units.json", audit_ledger(outcome))
        validate_atoms.check()


def test_report_counts_audit_units_without_an_outcome(archive, capsys):
    write_json("migration/lessons/test.json", {"frontmatter": {"id": "lesson.test"}, "units": ["test.unit"]})
    write_json("migration/crosswalk.json", {"test.unit": ["test.proposition"]})
    write_json("evidence/audit-units.json", audit_ledger(
        {"outcome": "not-machine-checkable", "assessor": "Astra", "reason": "A definition that asserts nothing."}))

    validate_atoms.check(report=True)

    section = capsys.readouterr().out.split("left without a check")[1].splitlines()
    assert section.count("| test | 3 | 2 | 0 | 0 | 1 |") == 1
    assert section.count("| Total | 3 | 2 | 0 | 0 | 1 |") == 1
