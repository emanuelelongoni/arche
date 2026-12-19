"""The book index: every printed unit has an entry, and links work in both directions."""
import copy
import json
import sys

import pytest

from conftest import REPO, TOOLS, run_tool

sys.path.insert(0, str(TOOLS))
import book_index  # noqa: E402

KNOWN = {"grp.one": {}, "grp.two": {}, "grp.one.proof": {}}
EDITION = {"code": "ZZ", "pages": 20, "printed": [[1, 0], [9, 3]], "chapters": {"1": {"title": "One", "pdf": [1, 9], "counts": {
    "results": 1, "examples": 0, "exercises": 2, "parts": 2, "answers": 1}}}}
PROOF = {"compare": "same", "atoms": ["grp.one.proof"]}
CHAPTER = {"edition": "ZZ", "chapter": "1",
           "expected": {"results": ["1.1"], "examples": [], "exercises": {"1": ["a", "b"], "2": []}, "answers": ["1"]},
           "entries": [
               {"id": "ZZ.t1.1", "kind": "result", "pdf": [2, 2], "about": "A.", "status": "exact",
                "atoms": ["grp.one"], "proof": PROOF},
               {"id": "ZZ.x1.1.a", "kind": "exercise", "pdf": [8, 8], "about": "B.", "status": "stronger",
                "atoms": ["grp.two"], "task": "set", "answer": {"pdf": [12, 12], "compare": "not-held"}},
               {"id": "ZZ.x1.1.b", "kind": "exercise", "pdf": [8, 8], "about": "C.", "status": "missing",
                "atoms": [], "task": "none", "gap": "All of it."},
               {"id": "ZZ.x1.2", "kind": "exercise", "pdf": [9, 9], "about": "D.", "status": "partial",
                "atoms": ["grp.two"], "task": "part", "gap": "The converse."}]}


def faults(tmp_path, change=lambda record: None, maps=None):
    record = copy.deepcopy(CHAPTER)
    change(record)
    (tmp_path / "edition.json").write_text(json.dumps(EDITION))
    (tmp_path / "chapter-1.json").write_text(json.dumps(record))
    return list(book_index.errors(tmp_path, KNOWN, maps or {}))


def test_a_complete_chapter_passes(tmp_path):
    assert faults(tmp_path) == []


def test_clauses_stand_for_their_unit(tmp_path):
    def split(record):
        first = record["entries"][0]
        record["entries"][0:1] = [dict(first, id="ZZ.t1.1.forward"), dict(first, id="ZZ.t1.1.back")]
    assert faults(tmp_path, split) == []


@pytest.mark.parametrize("change, message", [
    (lambda r: r["entries"].pop(0), "ZZ.t1.1: printed in chapter 1 but has no entry"),
    (lambda r: r["entries"].pop(2), "ZZ.x1.1.b: printed in chapter 1 but has no entry"),
    (lambda r: r["entries"].append(r["entries"][0]), "ZZ.t1.1: entered twice"),
    (lambda r: r["entries"][0].update(atoms=["grp.gone"]), "ZZ.t1.1: no atom named grp.gone"),
    (lambda r: r["entries"][0].update(proof={"compare": "same", "atoms": ["grp.gone"]}), "ZZ.t1.1: no atom named grp.gone"),
    (lambda r: r["entries"][1].pop("answer"), "ZZ.x1.1: the printed answer is not compared"),
    (lambda r: r["entries"][0].update(pdf=[11, 11]), "ZZ.t1.1: page outside chapter 1"),
    (lambda r: r["entries"][0].update(id="ZZ.t1.7"), "ZZ.t1.7: not among the labels expected in chapter 1"),
    (lambda r: r["entries"][0].update(id="ZZ.e1.1"), "ZZ.e1.1: the name does not fit chapter 1 and kind result"),
    (lambda r: (r["expected"]["exercises"].pop("2"), r["entries"].pop()), "chapter-1: 1 exercises, but edition.json counts 2"),
    (lambda r: r["entries"][0].update(record="ZZ.gone"), "ZZ.t1.1: no source map named ZZ.gone"),
])
def test_each_fault_is_named(tmp_path, change, message):
    assert message in faults(tmp_path, change)


def test_a_gap_must_be_described(tmp_path):
    assert any("gap" in fault for fault in faults(tmp_path, lambda r: r["entries"][2].pop("gap")))


@pytest.mark.parametrize("change", [
    lambda r: r["entries"][0].update(id="ZZ"),
    lambda r: r["entries"][0].update(id="ZZ.t1"),
    lambda r: r["entries"][3].pop("task"),
    lambda r: r["entries"][0].update(task="set"),
])
def test_a_malformed_record_is_reported_not_raised(tmp_path, change):
    assert len(faults(tmp_path, change)) == 1


def test_a_partly_held_exercise_is_never_counted_as_set(tmp_path):
    message = "ZZ.x1.2: an exercise held only in part cannot be set in full"
    assert message in faults(tmp_path, lambda r: r["entries"][3].update(task="set"))


def test_an_answer_under_another_number_needs_a_note(tmp_path):
    def move(record):
        record["entries"][3]["answer"] = {"pdf": [12, 12], "compare": "not-held"}
    assert faults(tmp_path, move) == ["ZZ.x1.2: no answer carries this number, so a note must say where it is"]


def test_a_deleted_chapter_is_noticed(tmp_path):
    faults(tmp_path)
    (tmp_path / "chapter-1.json").unlink()
    assert list(book_index.errors(tmp_path, KNOWN, {})) == ["chapter-1: no such file"]


def test_printed_pages_follow_the_dropped_blanks():
    assert book_index.pages(EDITION, [8, 9]) == "8–9 (8–6)"
    assert book_index.pages(EDITION, [12, 12]) == "12 (9)"


def test_formulas_survive_markdown():
    assert book_index.cell(r"$(1\,2) \in \{a\} | b$") == r"$(1\thinspace 2) \in \lbrace a\rbrace  \| b$"


def test_a_chapter_or_a_book_is_not_a_lookup():
    assert book_index.lookup("RG") == book_index.lookup("RG.x5") == []
    assert {row["id"] for row in book_index.lookup("RG.x2.1")} == {
        row["id"] for row in book_index.lookup("RG.x2.1") if row["id"].split(".")[2] == "1"}


def test_an_existing_source_map_must_be_linked(tmp_path):
    maps = {"ZZ.x1.2": [9, 9], "ZZ.p010.later": [10, 10]}
    assert faults(tmp_path, maps=maps) == ["ZZ.x1.2: source map for an indexed chapter that no entry names"]


def test_a_gap_row_needs_its_units(tmp_path):
    (tmp_path / "gaps.json").write_text(json.dumps([{"obligation": "O"}]))
    assert any("units" in fault for fault in faults(tmp_path))


def test_every_gap_is_listed_once(tmp_path):
    def listed(*units):
        (tmp_path / "gaps.json").write_text(json.dumps([{"obligation": "O", "units": units}]))
        return faults(tmp_path)
    assert listed("ZZ.x1.1.b", "ZZ.x1.2") == []
    assert listed("ZZ.x1.2") == ["ZZ.x1.1.b: named 0 times in gaps.json instead of once"]
    assert listed("ZZ.x1.1.b", "ZZ.x1.2", "ZZ.t1.1") == ["ZZ.t1.1: named in gaps.json but neither partial nor missing"]


def test_the_published_index_is_complete_and_its_pages_are_current():
    result = run_tool("book_index.py", "--check")
    assert result.returncode == 0, result.stdout + result.stderr


def test_follow_an_exercise_to_an_atom_and_back():
    there = run_tool("source.py", "RG.t5.10")
    assert there.returncode == 0, there.stdout + there.stderr
    row = json.loads(there.stdout)["book_index"][0]
    assert (REPO / row["page"]).exists()
    back = run_tool("source.py", row["atoms"][0])
    assert back.returncode == 0, back.stdout + back.stderr
    assert any(r["id"] == row["id"] and "match" in r["named_as"] for r in json.loads(back.stdout)["book_index"])


def test_an_unknown_name_still_fails():
    result = run_tool("source.py", "RG.x5.999")
    assert result.returncode == 1
    assert json.loads(result.stdout) == {"error": "unknown-source"}
