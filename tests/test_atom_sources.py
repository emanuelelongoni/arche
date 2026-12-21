"""Archived document IDs resolve citations without becoming mathematical targets."""
from collections import Counter
import json
from pathlib import Path
import shutil
import sys

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import validate_atoms


@pytest.fixture
def archive(tmp_path, monkeypatch):
    lib = tmp_path / "library"
    monkeypatch.setattr(validate_atoms, "LIB", lib)
    source = {"frontmatter": {"id": "lesson.test"}, "units": []}
    for path, value in {
        "migration/lessons/test.json": source,
        "clusters/test.json": {"inventory": {"statement": 1}},
        "migration/target-status.json": {"lesson.test": {"state": "source-document", "document": "migration/lessons/test.json"}},
        "migration/pending-references.json": {},
        "migration/pending-technique-links.json": [],
        "migration/crosswalk.json": {},
    }.items():
        target = lib / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(value))
    path = lib / "atoms" / "test" / "test.proposition.yaml"
    path.parent.mkdir(parents=True)
    atom = dict(id="test.proposition", kind="statement", cluster="test", status="draft",
                source={"path": "test.md"}, references=["lesson.test"], body="Test proposition.")
    path.write_text(yaml.safe_dump(atom))
    return path, atom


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


def test_archived_document_cannot_be_proved(archive):
    path, atom = archive
    path.write_text(yaml.safe_dump(dict(atom, kind="proof", proves="lesson.test")))
    with pytest.raises(ValueError, match="invalid proves target"):
        validate_atoms.check()


@pytest.fixture
def with_source(archive):
    lib = validate_atoms.LIB
    # A snapshot of exercises 11.18–20 and their successors, taken on 21 December
    # 2026, so that later work on the live finite-fields cluster cannot change the
    # counts below. Refresh it only when the atom or source schema requires it.
    library = Path(__file__).parent / "fixtures/library"
    (lib / "sources").mkdir()
    successors = set()
    for exercise in (18, 19, 20):
        name = f"sources/F.x11.{exercise}.json"
        shutil.copyfile(library / name, lib / name)
        successors.update(json.loads((lib / name).read_text())["successors"].values())
    assert len(successors) == 52
    # The common-stage route also cites root-choices. Leave out what depends on it.
    needs = {key: {row["atom"] for row in yaml.safe_load(
        (library / f"atoms/finite-fields/{key}.yaml").read_text()).get("requires", [])}
        for key in successors}
    while outside := {key for key in successors if not needs[key] <= successors}:
        successors -= outside
    assert len(successors) == 49
    for exercise in (18, 19, 20):
        path = lib / f"sources/F.x11.{exercise}.json"
        record = json.loads(path.read_text())
        record["successors"] = {part: key for part, key in record["successors"].items() if key in successors}
        for row in record["occurrences"].values():
            row["parts"] = [part for part in row["parts"] if part in record["successors"]]
        path.write_text(json.dumps(record))

    (lib / "atoms/finite-fields").mkdir()
    inventory = Counter()
    for key in sorted(successors):
        name = f"atoms/finite-fields/{key}.yaml"
        shutil.copyfile(library / name, lib / name)
        inventory[yaml.safe_load((lib / name).read_text())["kind"]] += 1
    cluster = "clusters/finite-fields.json"
    data = json.loads((library / cluster).read_text())
    data["anchors"] = [row for row in data["anchors"] if row["id"] in successors]
    assert {row["id"] for row in data["anchors"]} == successors
    data["inventory"] = inventory
    (lib / cluster).write_text(json.dumps(data))
    return archive


@pytest.mark.parametrize("consumer, capability", [
    ("fld.finite.splitting.witness", "read"),
    ("x.fld.finite.all-degrees", "apply"),
])
def test_refuting_a_claim_never_requires_it_in_the_reading_catalogue(with_source, consumer, capability):
    # The intact map includes a real refutation and the definitions used to read it.
    validate_atoms.check()
    path = validate_atoms.LIB / "atoms" / "finite-fields" / f"{consumer}.yaml"
    draft = yaml.safe_load(path.read_text())
    draft.setdefault("requires", []).append({
        "atom": "fld.finite.splitting", "capability": capability, "reason": "Try the proposal."
    })
    path.write_text(yaml.safe_dump(draft))
    with pytest.raises(ValueError, match="refuted-claim") as error:
        validate_atoms.check()
    assert consumer in str(error.value) and "fld.finite.splitting" in str(error.value)


@pytest.mark.parametrize("requirement", [
    "fld.finite.splitting",
    {"atom": "fld.finite.splitting", "capability": "read", "reason": "Try the proposal."},
])
def test_an_optional_hint_cannot_require_a_refuted_claim(with_source, requirement):
    path = validate_atoms.LIB / "atoms/finite-fields/x.fld.finite.all-degrees.yaml"
    draft = yaml.safe_load(path.read_text())
    hint = {"ask": "Try a linear polynomial.", "requires": ["fld.finite.context"]}
    draft["task"] = {"hints": [hint]}
    path.write_text(yaml.safe_dump(draft))
    validate_atoms.check()
    hint["requires"].append(requirement)
    path.write_text(yaml.safe_dump(draft))
    with pytest.raises(ValueError, match="refuted-claim") as error:
        validate_atoms.check()
    assert "hint" in str(error.value) and "fld.finite.splitting" in str(error.value)


@pytest.mark.parametrize("origin", ["library/evidence/one-way.md"])
def test_a_new_route_cannot_inherit_a_false_premise_from_a_legacy_record(archive, origin):
    path, atom = archive
    candidate = dict(atom, id="test.candidate", kind="refuted-claim")
    path.with_name("test.candidate.yaml").write_text(yaml.safe_dump(candidate))
    path.write_text(yaml.safe_dump(dict(atom, requires=[
        {"atom": "test.candidate", "capability": "read", "reason": "Older reading order."}
    ])))
    inventory = {"statement": 1, "refuted-claim": 1}
    cluster = validate_atoms.LIB / "clusters/test.json"
    cluster.write_text(json.dumps({"inventory": inventory}))
    validate_atoms.check()  # Existing group work remains separately owned.
    reading = dict(atom, id="test.reading", kind="explanation", source={"path": origin}, requires=[
        {"atom": atom["id"], "capability": "apply", "reason": "Use the group result."}
    ])
    path.with_name("test.reading.yaml").write_text(yaml.safe_dump(reading))
    cluster.write_text(json.dumps({"inventory": dict(inventory, explanation=1)}))
    with pytest.raises(ValueError, match="refuted-claim") as error:
        validate_atoms.check()
    assert all(key in str(error.value) for key in ("test.reading", atom["id"], "test.candidate"))


def test_occurrence_and_legacy_mentions_can_coexist(with_source, capsys):
    validate_atoms.check()
    report = capsys.readouterr().out
    assert "0 unresolved citation targets, 1 cited source documents" in report
    # 11.18 has four and 11.20 three. 11.19 adds a proposed correction
    # and two separate Archē occurrences for the extra task and its answer.
    assert "13 cited source occurrences" in report
    lib = validate_atoms.LIB
    rows = json.loads((lib / "sources/F.x11.19.json").read_text())["occurrences"]
    for key, occurrence, role in (
        ("x.fld.finite.another-family", "arche.finite.another-family", "original-practice"),
        ("x.fld.finite.another-family.solution", "arche.finite.another-family.answer", "independent-solution"),
    ):
        atom = yaml.safe_load((lib / f"atoms/finite-fields/{key}.yaml").read_text())
        assert occurrence in atom["references"]
        assert rows[occurrence]["role"] == role
        assert rows[occurrence]["origin"] == "Archē M047, library/evidence/finite-towers.md"


@pytest.mark.parametrize("edge, error", [
    ({"kind": "proof", "proves": "F.x11.19"}, "invalid proves target"),
    ({"requires": [{"atom": "F.x11.19.answer", "capability": "read", "reason": "Test."}]},
     "invalid required atom"),
])
def test_occurrence_cannot_be_a_mathematical_edge(with_source, edge, error):
    path, atom = with_source
    path.write_text(yaml.safe_dump(dict(atom, **edge)))
    with pytest.raises(ValueError, match=error):
        validate_atoms.check()


def test_preserve_exact_split_correspondence(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    data["successors"]["field"] = "test.proposition"
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="field"):
        validate_atoms.check()


def test_source_atom_cannot_be_orphaned_by_a_removed_part(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    del data["successors"]["field"]
    for row in data["occurrences"].values():
        if "field" in row["parts"]:
            row["parts"].remove("field")
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="field"):
        validate_atoms.check()


@pytest.mark.parametrize("bad", [
    {"pdf": [215, 237]}, {"pdf": [215, 214]}, {"y": -1},
    {"private_path": "private-copy.pdf"}, {"order": 2}, {"parts": []},
])
def test_invalid_or_private_locators_cannot_be_published(with_source, bad):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    data["occurrences"]["F.x11.19"].update(bad)
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="F.x11.19"):
        validate_atoms.check()


def test_each_split_keeps_all_its_recorded_appearances(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    data["occurrences"]["F.x11.19.answer"]["parts"].remove("field")
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="field"):
        validate_atoms.check()


def test_independent_solution_has_an_origin_and_no_printed_locator(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    # This fixture tests attribution only. It adds no live solution or proof.
    note = data["occurrences"]["arche.finite.cofinality"]
    note["role"] = "independent-solution"
    source.write_text(json.dumps(data))
    validate_atoms.check()
    note["pdf"] = [215, 215]
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="F.x11.19"):
        validate_atoms.check()


def test_changed_answer_label_needs_an_explicit_pairing(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    answer = data["occurrences"]["F.x11.19.answer"]
    answer["label"] = "20"
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="unresolved answer"):
        validate_atoms.check()
    answer["pairing"] = {"prompt": "F.x11.19", "reason": "Both discuss exhaustion by a directed family."}
    source.write_text(json.dumps(data))
    validate_atoms.check()
    answer["pairing"]["prompt"] = "F.x11.20"
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="unresolved answer"):
        validate_atoms.check()


@pytest.fixture
def printed_passage(archive):
    path, atom = archive
    key = "B.p079-082.pullback"
    source = validate_atoms.LIB / "sources" / f"{key}.json"
    source.parent.mkdir()
    source.write_text(json.dumps({
        "unit": key, "assignment": "M063", "passage": "B.p079-082",
        "edition": {"code": "B", "name": "Fixture", "version": "trial",
                    "pages": 153, "sha256": "0" * 64},
        "conventions": "Functions compose right to left.",
        "occurrences": {
            key: {"role": "passage", "section": "4.3.3", "label": "Pullback square",
                  "pdf": [81, 81], "printed": [81, 81], "y": 360.1, "order": 1,
                  "summary": "The diagram has two projections.", "parts": ["square"]},
        },
        "successors": {"square": "test.proposition"}, "gaps": {},
    }))
    atom.update(source={"path": f"library/sources/{key}.json", "part": "square"}, references=[key])
    path.write_text(yaml.safe_dump(atom))
    return source, path, atom


def test_a_printed_passage_can_anchor_a_correction_without_inventing_an_exercise(printed_passage):
    validate_atoms.check()


def test_numbered_question_cannot_be_relabelled_as_a_passage(with_source):
    source = validate_atoms.LIB / "sources/F.x11.19.json"
    data = json.loads(source.read_text())
    data["occurrences"]["F.x11.19"]["role"] = "passage"
    source.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="F.x11.19"):
        validate_atoms.check()


def test_a_passage_cannot_stand_in_for_an_answered_prompt(printed_passage):
    source, path, atom = printed_passage
    data = json.loads(source.read_text())
    rows = data["occurrences"]
    answer = source.stem + ".answer"
    rows[answer] = dict(rows[source.stem], role="supplied-answer", order=2, y=400)
    source.write_text(json.dumps(data))
    atom["references"].append(answer)
    path.write_text(yaml.safe_dump(atom))
    with pytest.raises(ValueError, match="unresolved answer"):
        validate_atoms.check()


@pytest.fixture
def second_edition(printed_passage):
    source, path, atom = printed_passage
    data = json.loads(source.read_text())
    key = "L.p093-096.square"
    data.update(unit=key, passage="L.p093-096", reuses={"square": source.stem})
    data["edition"]["code"] = "L"
    data["occurrences"] = {key: data["occurrences"][source.stem]}
    data["occurrences"][key]["pdf"] = [93, 93]
    second = source.with_name(key + ".json")
    second.write_text(json.dumps(data))
    return source, path, atom, second


def test_a_second_edition_cannot_reuse_a_different_successor(second_edition):
    source, path, atom, second = second_edition
    key = second.stem
    data = json.loads(second.read_text())
    with pytest.raises(ValueError, match="source correspondence"):
        validate_atoms.check()
    atom["references"].append(key)
    path.write_text(yaml.safe_dump(atom))
    validate_atoms.check()
    data["successors"]["square"] = "unrelated"
    second.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="unresolved reuse"):
        validate_atoms.check()


def test_a_second_edition_cannot_supply_a_missing_owner_occurrence(second_edition):
    source, path, atom, second = second_edition
    # The first edition only presents a different claim. Its square successor
    # is still listed and has a genuine occurrence in the second edition.
    data = json.loads(source.read_text())
    data["occurrences"][source.stem]["parts"] = ["other"]
    data["successors"]["other"] = "test.other"
    source.write_text(json.dumps(data))
    other = dict(atom, id="test.other", source=dict(atom["source"], part="other"))
    path.with_name("test.other.yaml").write_text(yaml.safe_dump(other))
    (validate_atoms.LIB / "clusters/test.json").write_text(json.dumps({"inventory": {"statement": 2}}))
    atom["references"] = [second.stem]
    path.write_text(yaml.safe_dump(atom))
    with pytest.raises(ValueError, match="square"):
        validate_atoms.check()
