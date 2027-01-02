"""tools/ledgers.py and the change of the review ledger: the same writes as before while there is one ledger, room that is
reserved, the export for other programs, and a rehearsal of the cutover with an old controller. Attacks on interrupted
deliveries are in test_ledgers_adversarial.py. No network and no credentials."""
import importlib
import json
import re
import subprocess
import sys
from pathlib import Path

import jsonschema
import pytest

import test_astra_handoff as h
import test_astra_work as t
from test_astra_handoff import ANSWER, NAME, REVIEW, reviewed
from test_astra_work import desk, git, github  # noqa: F401
from test_coordination import world  # noqa: F401

import ledgers

w, astra = t.w, t.astra
HOME = Path(__file__).resolve().parents[1]
BEFORE = "017f467e8e8c807b4b1f4cb7fd9e733891d06ad2"  # main before there could be a second ledger
OLD, NEW = 1242, 51242


@pytest.fixture
def before(tmp_path, monkeypatch):
    """The controller of BEFORE, from the Git objects of this repository, beside the present one."""
    if subprocess.run(["git", "-C", HOME, "cat-file", "-e", f"{BEFORE}:tools/astra.py"], capture_output=True).returncode:
        pytest.skip(f"{BEFORE} is not in this checkout")
    place = tmp_path / "before"
    place.mkdir()
    for name in ("astra", "astra_work"):
        (place / f"{name}.py").write_bytes(subprocess.run(["git", "-C", HOME, "show", f"{BEFORE}:tools/{name}.py"], capture_output=True, check=True).stdout)
    now = {name: sys.modules.pop(name) for name in ("astra", "astra_work")}
    try:
        monkeypatch.syspath_prepend(str(place))
        old = importlib.import_module("astra_work")
        assert Path(old.__file__).parent == place and not hasattr(old.astra, "LEDGERS")
    finally:
        sys.modules.update(now)
    monkeypatch.setattr(old, "SETTLE", 0)
    return old


def at_work(old, monkeypatch):
    """Let that controller work on the same stand-ins."""
    monkeypatch.setattr(old.astra, "ROOT", astra.ROOT)
    monkeypatch.setattr(old.astra, "blobs", [])
    monkeypatch.setattr(old.astra, "gh", lambda *a, **k: astra.gh(*a, **k))
    return old


@pytest.fixture
def switch(monkeypatch):
    def to(active):
        monkeypatch.setattr(astra, "LEDGERS", (OLD, NEW))
        monkeypatch.setattr(astra, "LEDGER", active)
    return to


# ---- one ledger: nothing changes ----

def a_day(tool, path):
    """Everything that writes to a ledger, with an answer and a second round."""
    a = tool.astra
    a.main(["mark", "atom:grp.a", "--sha", "HEAD", "--note", "x"])
    a.want(["atom:grp.a", "atom:grp.e"], 9)
    a.note_same(9, a.Tree("HEAD"), [("atom:grp.a", a.Tree("HEAD"), "only certificates")])
    for text, command in ((REVIEW, ["post"]), (ANSWER, ["answer"]), (REVIEW, ["post", "--settled"])):
        if command[0] == "post":
            tool.main(["next", "review"])
        path.write_text(text)
        tool.main([command[0], NAME, "--report", str(path), *command[1:]])


def test_with_one_ledger_every_write_is_that_of_the_controller_before(desk, github, tmp_path, monkeypatch, before):  # noqa: F811
    said = []
    for tool in (at_work(before, monkeypatch), w):
        github.clear()
        t.astra.git("fetch", "-q", "origin")
        writes, real = [], astra.gh
        with monkeypatch.context() as patch:
            def spy(path, body=None, method=None):
                if body is not None or method:
                    writes.append((path, method, body and re.sub(r'"at": "[^"]+"', '"at": ""', body["body"])))
                return real(path, body, method)
            patch.setattr(astra, "gh", spy)
            a_day(tool, tmp_path / "report.md")
        assert len(writes) > 9
        ids = {}  # the stand-in goes on counting
        text = re.sub(r"https://x/(\d+)|(?<=op )(\d+)|(?<=comments/)(\d+)|(?<=after\\\": )(\d+)",
                      lambda m: "#" + str(ids.setdefault(next(g for g in m.groups() if g), len(ids))), json.dumps(writes))
        said.append(json.loads(text.replace('\\"at\\": \\"\\"', "")))
        read = tool.astra.ledger()
        said[-1].append([len(read[0]), sorted(read[1]), len(read[2])])
    old, new = said
    # The one addition: a handoff names the ledger in its intent, and the turn after it no longer does.
    pinned = f', \\"ledger\\": {OLD}'
    assert json.dumps(new).count(pinned) == 3
    assert json.loads(json.dumps(new).replace(pinned, "")) == old


def test_production_has_one_ledger():
    assert (astra.LEDGERS, astra.LEDGER) == ((OLD,), OLD) and not ledgers.mistake()
    assert ledgers.configured((HOME / "tools/astra.py").read_text()) == ((OLD,), OLD)
    assert ledgers.configured("LEDGER = 1242\n") == ((OLD,), OLD)


# ---- room ----

def claim(comment, kind="review", state="done", place=OLD, **more):
    return dict(comment=comment, name=f"P{comment}", kind=kind, state=state, place=place, units=[f"page:p{comment}"],
                at=w.now().isoformat(), **more)


@pytest.mark.parametrize("piece, needs", [
    (dict(state="working"), (3, 1)), (dict(state="working", place=7), (1, 1)), (dict(turn=w.OPUS), (1, 1)),
    (dict(turn=w.OPUS, place=7), (0, 1)), (dict(turn=w.ASTRA), (3, 1)), (dict(turn=w.CLOSED), (0, 0)), (dict(state="back"), (0, 0)),
    (dict(turn=w.PENDING, pending={"phase": "answer"}), (1, 1)), (dict(turn=w.PENDING, pending={"phase": "report"}), (3, 1)),
    (dict(kind="certify", state="working"), (0, 3)), (dict(kind="certify", turn=w.OPUS), (0, 2))])
def test_what_a_piece_may_still_write_is_reserved(piece, needs):
    assert ledgers.costs(claim(1, **piece)) == needs
    assert ledgers.reserved([claim(1, **piece), claim(2, turn=w.CLOSED, after=1)]) == (0, 0)  # a later round took over


def test_each_state_has_its_own_word(desk, github, monkeypatch):  # noqa: F811
    monkeypatch.setattr(ledgers, "LIMIT", 20)
    monkeypatch.setattr(ledgers, "MARGIN", 4)

    def state(**more):
        return w.status(w.board())["state"] if not more else ledgers.situation(w.board(), w.BOARDS, w.BOARD, **more)[0]
    assert state() == "open" and state(left=0) == "empty"
    w.main(["next", "review"])
    assert state() == "open" and state(left=0) == "waiting"
    row, = ledgers.capacity(w.board(), w.BOARDS, w.BOARD)["ledgers"]
    assert row == dict(issue=OLD, active=True, comments=0, free=20, reserved=3, margin=4, open_to_new_work=13)
    say = lambda n, text="x": astra.gh(f"issues/{n}/comments", {"body": text})  # noqa: E731
    pause = say(w.BOARD, "/arche pause")
    assert state() == "paused"
    github[w.BOARD].remove(pause)
    for _ in range(11):  # by anybody, in any words
        say(OLD)
    assert state() == "full" and "missing for a new assignment" in w.status(w.board())["reason"]
    monkeypatch.setattr(ledgers, "behind", lambda: "origin/main has other ledgers")
    assert state() == "stale"
    monkeypatch.setattr(astra, "LEDGERS", (OLD, OLD))
    assert state() == "blocked"


def test_a_full_ledger_stops_new_reviews_and_neither_deliveries_nor_certificates(desk, github, tmp_path, monkeypatch):  # noqa: F811
    command = reviewed(tmp_path)  # two comments
    monkeypatch.setattr(ledgers, "LIMIT", 20)
    for _ in range(12):
        astra.gh(f"issues/{OLD}/comments", {"body": "x"})
    monkeypatch.setattr(ledgers, "MARGIN", 4)
    (desk / "library/developments/dev.new.md").write_text("Another.\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "new")
    git(desk, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")
    claims = len(w.board())
    with pytest.raises(ledgers.Stop, match="full: #1242 has 6 of 20 .*Nothing was claimed. Certificates need no ledger"):
        w.main(["next", "review"])
    assert len(w.board()) == claims
    w.main(command)
    assert w.board()[0]["turn"] == w.ASTRA
    w.main(["next", "certify"])
    assert w.board()[-1]["kind"] == "certify"


# ---- for the reader of another program ----

def test_the_export_and_its_example_have_the_published_shape(desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    schema = json.loads((HOME / "docs/agents/ledger-export.schema.json").read_text())
    example = json.loads((HOME / "docs/agents/ledger-export.example.json").read_text())
    jsonschema.validate(example, schema)
    assert example["version"] == ledgers.FORMAT
    astra.want(["atom:grp.a"], 9)
    reviewed(tmp_path)
    switch(NEW)
    monkeypatch.setattr(ledgers, "behind", lambda: None)
    astra.main(["mark", "atom:grp.a", "--sha", "HEAD", "--note", "x"])
    astra.note_same(9, astra.Tree("HEAD"), [("atom:grp.a", astra.Tree("HEAD"), "x")])
    out = ledgers.export()
    jsonschema.validate(out, schema)
    assert [r["kind"] for r in out["records"]] == ["wanted", "read", "read", "read", "same"]
    assert [r["ledger"] for r in out["records"]] == [OLD, OLD, OLD, NEW, NEW]
    assert [r["comment"] for r in out["records"]] == sorted(r["comment"] for r in out["records"])
    assert "Check @" not in json.dumps(out)  # no text of a report
    read = [(r["unit"], r["text"], r["url"], r["ledger"]) for r in astra.ledger()[0]]
    assert [(r["unit"], r["text"], r["url"], r["ledger"]) for r in out["records"] if r["kind"] == "read"] == read
    monkeypatch.setattr(ledgers, "behind", lambda: "other ledgers")
    assert not ledgers.export()["complete"]
    monkeypatch.setenv("ARCHE_GITHUB_STALE", "1")
    with pytest.raises(ledgers.Stop, match="old answers"):
        ledgers.export()


# ---- the cutover, rehearsed ----

def failing(**more):
    return [text for fine, text in ledgers.check(**more) if not fine]


def test_a_rehearsal_of_the_cutover_with_an_old_controller_and_of_the_way_back(desk, github, tmp_path, monkeypatch, before, switch):  # noqa: F811
    old, hub = at_work(before, monkeypatch), h.Hub(monkeypatch)
    say = lambda n, text: astra.gh(f"issues/{n}/comments", {"body": text})  # noqa: E731
    report = tmp_path / "report.md"

    # Before: an old session holds a review, and its handoff stops halfway.
    old.main(["next", "review"])
    say(w.BOARD, "/arche pause")
    say(NEW, "This issue goes on from #1242.")
    problems = failing(successor=NEW)
    assert len(problems) == 1 and "no session holds a piece: ReadDevA1" in problems[0]
    report.write_text(REVIEW)
    hub.fail = (len(hub.writes) + 2, "crash")
    with pytest.raises(RuntimeError):
        old.main(["post", NAME, "--report", str(report)])
    hub.fail = None
    assert any("no handoff stopped halfway: ReadDevA1" in p for p in failing(successor=NEW))
    w.main(["recover", NAME])  # by the present controller; the old one did not name a ledger in its intent
    assert not failing(successor=NEW)
    with pytest.raises(SystemExit, match="paused"):
        w.main(["next", "certify"])

    # The switch.
    switch(NEW)
    resumed = say(w.BOARD, "/arche resume")["id"]
    kept = len(github[OLD])
    report.write_text(ANSWER)
    w.main(["answer", NAME, "--report", str(report)])
    w.main(["next", "review"])
    report.write_text(REVIEW)
    w.main(["post", NAME, "--report", str(report), "--settled"])
    assert len(github[OLD]) == kept and len(github[NEW]) == 1 + 3
    assert not failing(since=resumed) and w.status(w.board())["state"] == "open"
    assert [x["ledger"] for x in astra.ledger()[0]] == [OLD, OLD, NEW, NEW]
    done = w.board()[-1]
    assert done["trail"] == [{"on": OLD, "said": done["trail"][0]["said"]}] and done["place"] == NEW

    # An old controller that nobody stopped: it writes to the old ledger, that is found, and it still counts.
    assert len(old.astra.ledger()[0]) == 2  # it does not see the successor
    old.astra.main(["mark", "atom:grp.e", "--sha", "HEAD", "--note", "late"])
    assert any(github[OLD][-1]["html_url"] in p for p in failing(since=resumed))
    assert astra.ledger()[0][-1]["unit"] == "atom:grp.e"

    # The way back keeps the successor in the list.
    everything = [(r["unit"], r["text"], r["url"]) for r in astra.ledger()[0]]
    switch(OLD)
    astra.main(["mark", "atom:grp.a", "--sha", "HEAD", "--note", "after"])
    assert len(github[NEW]) == 4
    assert [(r["unit"], r["text"], r["url"]) for r in astra.ledger()[0]][:-1] == everything
    assert not failing()


def test_the_coordination_tool_reads_a_discussion_from_both_ledgers(world, tmp_path, switch):  # noqa: F811
    path = tmp_path / "report.md"
    w.main(["next", "review"])
    path.write_text(REVIEW)
    w.main(["post", NAME, "--report", str(path)])
    cursor = world.ask("changes")["cursor"]
    switch(NEW)
    path.write_text(ANSWER)
    w.main(["answer", NAME, "--report", str(path)])
    got, status = world.ask("get", name=NAME), world.ask("status")
    assert got["discussion"]["on"] == NEW and len(got["discussion"]["earlier"]) == 1
    assert [r["issue"] for r in status["capacity"]["ledgers"]] == [OLD, NEW] and status["ledger"] == NEW
    text = world.ask("read", ref=f"discussion:{NAME}")
    refs = [e["text"] for e in text["excerpts"]]
    assert any("review of dev.a" in x for x in refs) and any("Corrected at" in x for x in refs)
    events = world.ask("changes", cursor=cursor, work=NAME)["events"]
    assert {e["on"] for e in events} == {w.BOARD, NEW}
