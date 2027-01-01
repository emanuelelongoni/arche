import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import quality  # noqa: E402

ITEMS = {"version": 2, "floor": [{"id": "pull", "since": 1}, {"id": "tool", "since": 2, "where": "It has a tool."}],
         "palette": []}


def record(*passes, version=2, state="now"):
    return {"passes": [{"pass": p, "checklist": version, "state": state} for p in passes]}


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
    (record("draft", "lift", "spark", "check"), "nothing"),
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


def test_the_checklist_and_the_records_in_the_repository():
    assert quality.problems() == []
