import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import quality  # noqa: E402

ITEMS = {"version": 2, "floor": [{"id": "pull", "since": 1}, {"id": "tool", "since": 2, "where": "It has a tool."}],
         "palette": []}


def record(*passes, version=2, state="now", learned=()):
    return {"passes": [{"pass": p, "checklist": version, "state": state} for p in passes],
            "learned": [{"after": n} for n in learned]}


@pytest.fixture
def library(tmp_path):
    for folder in ("docs/quality", "library/quality", "library/drills", "library/developments/dev.a.b"):
        (tmp_path / folder).mkdir(parents=True)
    (tmp_path / "docs/quality/checklist.yaml").write_text(yaml.safe_dump(ITEMS))
    (tmp_path / "library/developments/dev.a.b.md").write_text("---\nid: dev.a.b\n---\nA text.\n")
    (tmp_path / "library/drills/dev.a.b.yaml").write_text("x:\n  question: Why?\n  lean: {status: open}\n")
    return tmp_path


@pytest.mark.parametrize("done, after", [
    (None, "lift"),
    (record("draft"), "lift"),
    (record("draft", "lift"), "spark"),
    (record("draft", "lift", "spark"), "check"),
    (record("draft", "lift", "spark", "lift"), "spark"),
    (record("draft", "lift", "spark", "check"), "note what other texts can learn from it (learned)"),
    (record("draft", "lift", "spark", "check", learned=[4]), "nothing"),
    (record("lift", "spark", "check", "lift", "spark", "check", learned=[3]),
     "note what other texts can learn from it (learned)"),
    (record("draft", "lift", "spark", "check", state="before"), "check (the text has changed since)"),
    (record("draft", "lift", "spark", "check", version=1), "look at the new items: tool"),
])
def test_what_comes_next(done, after):
    assert quality.situation(done, "now", ITEMS)[1] == after


@pytest.mark.parametrize("passes, ready", [
    (None, False), (["draft"], False), (["draft", "lift"], False), (["lift", "spark"], True),
    (["draft", "lift", "spark"], True), (["lift", "spark", "lift"], False), (["spark"], False),
])
def test_astra_waits_for_the_three_passes(library, passes, ready):
    if passes:
        (library / "library/quality/dev.a.b.yaml").write_text(yaml.safe_dump(record(*passes)))
    assert quality.ready_for_astra("dev.a.b", library) is ready


def test_the_state_follows_the_reader_and_not_the_certificates(library):
    before = quality.state("dev.a.b", library)
    (library / "library/drills/dev.a.b.yaml").write_text("x:\n  question: Why?\n  lean: {status: certified}\n")
    (library / "library/developments/dev.a.b.md").write_text("---\nid: dev.a.b\nraised: 2027-01-01\n---\nA text.\n")
    assert quality.state("dev.a.b", library) == before
    (library / "library/developments/dev.a.b.md").write_text("---\nid: dev.a.b\n---\nA better text.\n")
    assert quality.state("dev.a.b", library) != before


def test_a_verdict_needs_a_place_and_a_remedy():
    floor = {i["id"]: i for i in ITEMS["floor"]}
    good = {"pull": {"is": "meets", "at": "here"}, "tool": {"is": "none"}}
    assert quality.wrong_verdicts({"checklist": 2, "verdicts": good}, floor) == []
    for bad in ({"is": "meets"}, {"is": "slip", "at": "here"}, {"is": "nearly", "at": "here"}, {"is": "none"}):
        assert len(quality.wrong_verdicts({"checklist": 2, "verdicts": {**good, "pull": bad}}, floor)) == 1
    assert quality.wrong_verdicts({"checklist": 2, "verdicts": {"pull": good["pull"]}}, floor) == ["no verdict on tool"]


@pytest.mark.parametrize("answers, after", [
    (["again"], "a second round"), (["again", "again"], "set it aside"), (["again", "yes"], "note what"), (["yes"], "note what"),
])
def test_a_page_that_does_not_stand_goes_back(answers, after):
    done = record(*["lift", "spark", "check"] * len(answers))
    for entry, stands in zip(done["passes"][2::3], answers):
        entry |= {"stands": stands}
    assert quality.situation(done, "now", ITEMS)[1].startswith(after)


@pytest.mark.parametrize("won, sure, after", [("new", 84, "check"), ("new", 66, "another round"), ("old", 90, "another round")])
def test_a_comparison_is_not_asked_for_but_counts(won, sure, after):
    done = record("lift", "spark", "compare")
    done["passes"][2] |= {"won": won, "sure": sure}
    assert quality.situation(done, "now", ITEMS)[1].startswith(after)


def test_the_questions_come_without_hints_and_answers(tmp_path):
    (tmp_path / "library/developments").mkdir(parents=True)
    (tmp_path / "library/developments/dev.a.md").write_text(
        "---\nid: dev.a\n---\n:::write one proof | Title\nShow it.\n+++ hint\nHINT\n+++\nANSWER\n:::\n")
    assert quality.questions("dev.a", tmp_path) == ["## Title\nShow it."]


def test_a_note_says_what_it_is_about_and_who_saw_it():
    note = {"kind": "worked", "about": "pull", "seen_by": "reader", "by": "Opus 5.6", "date": "2027-01-01",
            "checklist": 2, "after": 3, "says": "A game came first."}
    assert quality.wrong_note(note, {"pull", "new"}) == []
    assert len(quality.wrong_note({**note, "about": "pul"}, {"pull", "new"})) == 1
    assert len(quality.wrong_note({**note, "seen_by": None}, {"pull", "new"})) == 1
    nothing = {k: v for k, v in note.items() if k not in ("about", "seen_by")} | {"kind": "nothing"}
    assert quality.wrong_note(nothing, {"pull"}) == []


def test_only_notes_without_a_decision_are_shown():
    notes = [{"kind": "worked", "about": "pull"}, {"kind": "nothing"}, {"kind": "failed", "about": "lift"}]
    found = quality.undecided({"dev.a.b": {"learned": notes}}, {"dev.a.b#1": "3: in the floor"})
    assert [mark for mark, _ in found["lift"]] == ["dev.a.b#3"] and list(found) == ["lift"]


def test_the_checklist_and_the_records_in_the_repository():
    assert quality.problems() == []


def test_place_says_what_all_readers_know_and_what_later_ones_take(library):
    folder = library / "docs/proposals/levels/designs"
    folder.mkdir(parents=True)
    (folder / "one.yaml").write_text(yaml.safe_dump({"question": "What is one?", "readings": [
        {"id": "first", "question": "First?", "exists": "dev.a.first"},
        {"id": "aside", "question": "Aside?"},
        {"id": "here", "question": "Here?", "exists": "dev.a.b", "role": "spine", "needs": {"two/start": "The start."}}]}))
    (folder / "two.yaml").write_text(yaml.safe_dump({"question": "What is two?", "readings": [
        {"id": "start", "question": "Start?", "needs": {"one/first": "The first."}},
        {"id": "late", "question": "Late?", "needs": {"one/here": "The theorem."}}]}))
    said = "\n".join(quality.place("dev.a.b", library))
    assert "reading 3 of 3, role: spine" in said
    assert "uses\n- Start? (two/start, not written): The start." in said
    assert "before that\n- First? (dev.a.first)" in said
    assert "every path\n- before: Aside? (one/aside, not written)" in said
    assert said.endswith("take from it\n- Late? (two/late, not written): The theorem.")
    assert "its place is not known" in quality.place("dev.a.c", library)[0]


def test_a_margin_note_that_is_gone_is_found_by_its_mark(library):
    path = library / "library/developments/dev.a.b.md"
    path.write_text("A [word][^kept] and [another][^gone].\n\n[^kept]: Here.\n[^unused]: There.\n")
    assert quality.missing_notes("dev.a.b", library) == ["gone"]
