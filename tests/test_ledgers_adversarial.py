"""Attacks on review evidence that lies on more than one issue: interruptions around every write with a change of the ledger
in between, full issues, repeated and overlapping recoveries, a way back, and records that were edited or deleted.

No network and no credentials. GitHub is the stand-in of test_astra_work.py. `Hub` also refuses a comment on a full issue."""
import argparse
import copy
import hashlib
import itertools
import json
import os
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import ledgers  # noqa: E402
import test_astra_handoff as h  # noqa: E402
import test_astra_work as t  # noqa: E402
from test_astra_handoff import ANSWER, NAME, REVIEW, SIGNED  # noqa: E402
from test_astra_work import desk, git, github  # noqa: E402, F401
from test_coordination import world  # noqa: E402, F401

w, astra = t.w, t.astra
OLD, NEW, NEW_BOARD = 1242, 51242, 53191
OLD_BOARD = w.BOARD
BOTH = (OLD, NEW)
AHEAD = astra.AHEAD.removeprefix("origin/")


class Hub(h.Hub):
    """Refuses a comment on a full issue, and remembers what was deleted."""

    def __init__(self, monkeypatch, said):
        super().__init__(monkeypatch)
        self.said, self.deleted = said, []

    def __call__(self, path, body=None, method=None):
        if method == "DELETE":
            self.deleted.append(path)
            return self.real(path, body, method)
        issue = re.fullmatch(r"issues/(\d+)/comments", path)
        if body is not None and issue and len(self.said.get(int(issue[1]), [])) >= ledgers.LIMIT:
            self.writes.append((path, dict(body)))
            raise RuntimeError(f"GitHub refused {path}: Commenting is disabled on issues with more than 2500 comments")
        return super().__call__(path, body, method)


@pytest.fixture(autouse=True)
def path(monkeypatch):
    """Each call of the controller makes PATH longer; after some thousand of them no program would start."""
    monkeypatch.setenv("PATH", os.environ["PATH"])


@pytest.fixture
def hub(desk, github, monkeypatch):  # noqa: F811
    monkeypatch.setattr(ledgers, "MARGIN", 0)
    return Hub(monkeypatch, github)


@pytest.fixture
def switch(monkeypatch):
    """Take another ledger. All of them stay listed. With `board`, the claims go on at another issue too."""
    def to(active, every=BOTH, board=False):
        monkeypatch.setattr(astra, "LEDGERS", every)
        monkeypatch.setattr(astra, "LEDGER", active)
        if board:
            monkeypatch.setattr(w, "BOARDS", (1686, OLD_BOARD, NEW_BOARD))
            monkeypatch.setattr(w, "BOARD", NEW_BOARD if active == NEW else OLD_BOARD)
    return to


def fill(github, issue, free=0):  # noqa: F811
    """Comments of others until this many places are left."""
    some = github.setdefault(issue, [])
    while len(some) < ledgers.LIMIT - free:
        astra.gh(f"issues/{issue}/comments", {"body": "a note"})


def content(github):  # noqa: F811
    """A copy of all issues that hold something: the stand-in begins an empty one when it is only asked for."""
    return copy.deepcopy({n: some for n, some in github.items() if some})


def said_on(github):  # noqa: F811
    return {c["html_url"]: (n, c) for n, some in github.items() if n != "pulls" for c in some}


def steps(github, step):  # noqa: F811
    """The comments that hold the marker of this step, wherever they are."""
    return [(n, c) for n, c in said_on(github).values() if re.search(rf"<!-- arche-op \d+-\w+-{step} -->", c["body"])]


def sound(github, hub, name, turn=None):  # noqa: F811
    """What has to hold after a delivery, however often it was interrupted."""
    where, claims = said_on(github), w.board()
    marks = [m for _, c in where.values() for m in re.findall(r"<!-- arche-op (\S+) -->", c["body"])]
    assert len(marks) == len(set(marks)), f"doubled: {marks}"
    assert not hub.deleted and not [c for c in claims if c.get("pending") or c.get("turn") == w.PENDING]
    chain = [c for c in claims if c["name"] == name]
    claim = chain[-1]
    assert turn is None or claim["turn"] == turn
    known = set()
    for c in chain:
        if c.get("said"):
            assert where[c["said"]][0] == c["place"], f"said is on #{where[c['said']][0]}, place says #{c['place']}"
        for stop in c.get("trail", []):
            assert where[stop["said"]][0] == stop["on"], f"trail says #{stop['on']}, it is on #{where[stop['said']][0]}"
        links = [s["said"] for s in c.get("trail", [])]
        assert len(links) == len(set(links)), f"a place stands twice in the trail: {c['trail']}"
        known |= {c.get("place")} | {s["on"] for s in c.get("trail", [])}
    for n, c in steps(github, "discussion"):
        assert n in known, f"{c['html_url']} on #{n} cannot be found from the claim"
        for link in re.findall(r"This goes on from (\S+)", c["body"]):
            assert link in where and link != c["html_url"]
    read, _, _ = astra.ledger()
    for _, c in steps(github, "ledger"):
        assert where[re.search(r": read, (\S+)", c["body"])[1]][0] in known
    return claim, read


# ---- 1. partial delivery ----

FLOWS = {"post": 4, "post in a pull request": 4, "answer": 3, "answer in a pull request": 3, "finish": 5, "finish without certificates": 3}


def prepare(flow, desk, github, tmp_path, monkeypatch):  # noqa: F811
    """Everything up to the delivery. (name, command, the turn after it)"""
    path = tmp_path / "report.md"
    if "in a pull" in flow:
        git(desk, "checkout", "-q", "-b", "claude/text")
        (desk / "library/developments/dev.a.md").write_text("A reading on its way.\n")
        (desk / "library/drills/dev.a.yaml").write_text("piles: [1]\n")
        git(desk, "commit", "-qam", "text")
        git(desk, "push", "-q", "origin", "claude/text")
        git(desk, "checkout", "-q", "main")
        github["pulls"] = [t.pull(7, "claude/text")]
    if flow.startswith("finish"):
        w.main(["next", "certify"])
        run = w.run
        monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
        monkeypatch.setattr(w, "writers", lambda claim: 7)
        if flow == "finish":
            t.certificate(desk, "COne1", ["grp.a.p", "grp.b.p"])
        path.write_text(f"## {astra.NAME} certificates: COne1\ngrp.a.p and grp.b.p: a word on each.\n")
        return "COne1", ["finish", "COne1", "--report", str(path)], w.OPUS
    w.main(["next", "review"])
    path.write_text(REVIEW)
    assert w.board()[0]["place"] == (7 if "in a pull" in flow else OLD)
    if flow.startswith("post"):
        return NAME, ["post", NAME, "--report", str(path)], w.OPUS
    w.main(["post", NAME, "--report", str(path)])
    path.write_text(ANSWER)
    return NAME, ["answer", NAME, "--report", str(path)], w.ASTRA


def quick(monkeypatch):
    """For many deliveries of one piece. Git gives the same answers each time, so they are kept. The fetch and the
    comparison with main have tests of their own."""
    def remember(ask):
        kept = {}

        def answer(*args, **more):
            key = (*map(str, args), *more.items())
            if key not in kept:
                kept[key] = ask(*args, **more)
            return kept[key]
        return answer
    monkeypatch.setattr(ledgers, "follow_main", lambda *a: None)
    monkeypatch.setattr(w, "refresh", lambda: None)
    monkeypatch.setattr(astra, "git", remember(astra.git))
    monkeypatch.setattr(w, "run", remember(w.run))


def ways(first):
    """What comes between the interruption and the end: [(the ledger then, where the recovery is interrupted or None)]"""
    other = NEW if first == OLD else OLD
    yield [(other, None)]
    for step in range(5):
        for how in ("crash", "lost reply"):
            yield [(other, (step, how))]
            yield [(other, (step, how)), (first, None)]
            yield [(other, (step, how)), (first, (0, how))]


@pytest.mark.parametrize("flow", FLOWS)
def test_any_interruption_with_a_switch_or_the_way_back_after_it(hub, desk, github, tmp_path, monkeypatch, switch, flow):  # noqa: F811
    name, command, turn = prepare(flow, desk, github, tmp_path, monkeypatch)
    quick(monkeypatch)
    kept, failed, tried = copy.deepcopy(github), {}, 0
    for first, how, step, way in ((a, b, c, d) for a in BOTH for b in ("crash", "lost reply") for c in range(FLOWS[flow]) for d in ways(a)):
        github.clear()
        github.update(copy.deepcopy(kept))
        hub.pulls = []
        begun = len(w.board()[0].get("said", ""))
        switch(first, board=True)

        def go_on(cut=None):
            """One more try, of the recovery or, if nothing was stored, of the command itself. False if none is needed."""
            claim = w.board()[0]
            more = ["recover", name] if claim.get("pending") else command if claim["state"] == "working" or (
                begun and claim["turn"] == w.OPUS) else None
            if not more:
                return False
            return hub.interrupt(*cut, *more) if cut else w.main(more) is None
        assert hub.interrupt(step, how, *command)
        reached = True
        for active, cut in way:
            switch(active, board=True)
            reached = go_on(cut) and reached
        if not reached and way != [(way[0][0], None)]:
            continue  # the interruption lay behind the end, so an easier way has covered this one
        tried += 1
        try:
            go_on()
            claim, read = sound(github, hub, name, turn)
            assert len(read) == (0 if flow.startswith("finish") else 2), "the reading and its drills, once each"
            assert len(hub.pulls) == (flow == "finish")
            with pytest.raises(SystemExit, match="expected one pending"):
                w.main(["recover", name])
        except (AssertionError, SystemExit, RuntimeError, KeyError) as error:
            failed[first, how, step, str(way)] = f"{type(error).__name__}: {str(error).splitlines()[0]}"
    assert tried > 40
    assert not failed, f"{len(failed)} of {tried}: " + "\n".join(f"{k}: {v}" for k, v in list(failed.items())[:6])


# ---- 2. full issues ----

def small(monkeypatch, limit=30, margin=0):
    monkeypatch.setattr(ledgers, "LIMIT", limit)
    monkeypatch.setattr(ledgers, "MARGIN", margin)


@pytest.mark.parametrize("flow, free", [("post", 0), ("post", 1), ("post in a pull request", 0), ("answer", 0)])
def test_a_ledger_that_is_full_before_the_start_gets_nothing(hub, desk, github, tmp_path, monkeypatch, switch, flow, free):  # noqa: F811
    name, command, turn = prepare(flow, desk, github, tmp_path, monkeypatch)
    small(monkeypatch)
    fill(github, OLD, free)
    kept, done = content(github), len(hub.writes)
    for _ in range(2):
        with pytest.raises(ledgers.Stop) as stop:
            w.main(command)
        assert stop.value.state == "full" and content(github) == kept and len(hub.writes) == done
    switch(NEW)
    w.main(command)
    claim, read = sound(github, hub, name, turn)
    assert len(github[OLD]) == len(kept[OLD]) and len(read) == 2


def test_a_full_pull_request_or_claim_board_stops_certificates_before_the_first_comment(hub, desk, github, tmp_path, monkeypatch):  # noqa: F811
    _, command, _ = prepare("finish without certificates", desk, github, tmp_path, monkeypatch)
    small(monkeypatch)
    for issue in (7, w.BOARD):
        fill(github, issue)
        kept, done = content(github), len(hub.writes)
        with pytest.raises(ledgers.Stop, match=f"#{issue} has 0 places"):
            w.main(command)
        assert content(github) == kept and len(hub.writes) == done
        del github[issue][-1]
        if issue == 7:
            del github[7][-1]


@pytest.mark.parametrize("flow, step", [("post", 1), ("post", 2), ("post in a pull request", 2), ("answer", 1)])
def test_a_ledger_that_fills_during_a_delivery(hub, desk, github, tmp_path, monkeypatch, switch, flow, step):  # noqa: F811
    """`step` is the write that finds no place: 1 after the pending claim, 2 after the discussion."""
    name, command, turn = prepare(flow, desk, github, tmp_path, monkeypatch)
    small(monkeypatch)
    real = astra.history

    def filling(issue):  # others take the last places just before the look that comes before this write
        if issue == OLD and len(hub.writes) == start + step:
            fill(github, OLD)
            hub.writes[start + step:] = []
        return real(issue)
    start = len(hub.writes)
    monkeypatch.setattr(astra, "history", filling)
    with pytest.raises(ledgers.Stop, match="stays pending"):
        w.main(command)
    monkeypatch.setattr(astra, "history", real)
    kept = content(github)
    for _ in range(2):  # without a successor it waits, and changes nothing
        with pytest.raises(ledgers.Stop) as stop:
            w.main(["recover", name])
        assert stop.value.state == "full" and content(github) == kept
    assert [c["name"] for c in w.status(w.board())["pending"]] == [name]
    switch(NEW)
    w.main(["recover", name])
    claim, read = sound(github, hub, name, turn)
    assert len(read) == 2 and len(github[OLD]) == ledgers.LIMIT
    assert claim["place"] == (7 if "pull" in flow else NEW if step == 1 else OLD)


def test_the_last_place_goes_between_the_look_and_the_write(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    small(monkeypatch)
    hub.before[len(hub.writes) + 1] = lambda: fill(github, OLD)
    refuse = Hub.__call__

    def late(self, path, body=None, method=None):  # the stand-in looks again after the others have written
        if body is not None and path == f"issues/{OLD}/comments" and len(self.writes) in self.before:
            self.before.pop(len(self.writes))()
        return refuse(self, path, body, method)
    monkeypatch.setattr(Hub, "__call__", late)
    with pytest.raises(RuntimeError, match="refused"):
        w.main(command)
    switch(NEW)
    w.main(["recover", name])
    assert len(sound(github, hub, name, turn)[1]) == 2


def test_automatic_records_leave_the_places_that_begun_work_needs(hub, desk, github, tmp_path, monkeypatch):  # noqa: F811
    """A review was admitted because three places were free for it. `want`, `same` and `mark` may not take them."""
    small(monkeypatch, limit=10, margin=1)
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    fill(github, OLD, free=4)
    for _ in range(4):
        try:
            astra.want(["atom:grp.a"], 9)
        except ledgers.Stop:
            break
    w.main(command)
    tmp_path.joinpath("report.md").write_text(ANSWER)
    w.main(["answer", name, "--report", command[-1]])
    sound(github, hub, name, w.ASTRA)


@pytest.mark.parametrize("full", [OLD, OLD_BOARD])
def test_no_review_is_given_out_without_room_for_all_of_it(hub, github, monkeypatch, switch, full):  # noqa: F811
    small(monkeypatch)
    fill(github, full, free=1)
    kept = content(github)
    with pytest.raises(ledgers.Stop, match="Nothing was claimed") as stop:
        w.main(["next", "review"])
    assert stop.value.state == "full" and content(github) == kept
    if full == OLD:
        w.main(["next", "certify"])  # it needs no ledger
        switch(NEW)
        w.main(["next", "review"])
        assert w.board()[-1]["place"] == NEW


# ---- 3. replay ----

@pytest.mark.parametrize("flow", ["post", "answer"])
def test_two_recoveries_at_once_after_a_switch(hub, desk, github, tmp_path, monkeypatch, switch, flow):  # noqa: F811
    """The second one runs to its end just before one write of the first. Equal copies are possible only if both looked
    before either wrote; the change of the destination is a write, so the first one has to look again after it."""
    name, command, turn = prepare(flow, desk, github, tmp_path, monkeypatch)
    quick(monkeypatch)
    kept, failed = copy.deepcopy(github), []
    for step, how in ((1, "crash"), *([(2, "crash")] if flow == "post" else [])):
        github.clear()
        github.update(copy.deepcopy(kept))
        switch(OLD)
        assert hub.interrupt(step, how, *command)
        switch(NEW)
        hub.before = {len(hub.writes): lambda: w.main(["recover", name])}  # at the new pin of the first one
        try:
            w.main(["recover", name])
        except SystemExit:
            pass
        while [c for c in w.board() if c.get("pending")]:
            w.main(["recover", name])
        try:
            sound(github, hub, name, turn)
        except AssertionError as error:
            failed.append((step, str(error).splitlines()[0]))
    assert not failed


@pytest.mark.parametrize("claude", [False, True], ids=["plain", "attribution behind the record"])
@pytest.mark.parametrize("step", [1, 2])
@pytest.mark.parametrize("flow", ["post", "answer"])
def test_a_pending_claim_of_the_controller_before_this_change(hub, desk, github, tmp_path, monkeypatch, switch, flow, step, claude):  # noqa: F811
    name, command, turn = prepare(flow, desk, github, tmp_path, monkeypatch)
    hub.claude = claude
    if flow == "answer" and claude:  # it stored the attribution under the digest, and GitHub's side moved it
        monkeypatch.setattr(w, "report", lambda *a: ANSWER + SIGNED)
    assert hub.interrupt(step, "crash" if step == 1 else "lost reply" if flow == "post" else "crash", *command)
    comment = h.claim_comment(github)
    claim = json.loads(w.CLAIM.search(comment["body"])[1])
    claim["pending"].pop("ledger", None)
    before, after = comment["body"].split("<!-- astra-claim ")[0], SIGNED if claude else ""
    comment["body"] = before + w.written(claim, "x").split("\n\n", 1)[1] + after
    switch(NEW)
    w.main(["recover", name])
    claim, read = sound(github, hub, name, turn)
    assert len(read) == 2


def test_an_old_pending_claim_that_left_a_closed_pull_request(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    """The earlier controller put `place` on the ledger and kept `said` from the pull request, without a trail."""
    name, command, turn = prepare("answer in a pull request", desk, github, tmp_path, monkeypatch)
    github["pulls"] = []
    report, = github[7][:1]
    here = f"https://github.com/{astra.REPO}/pull/7#issuecomment-{report['id']}"  # as on GitHub, an address names its place
    for _, c in said_on(github).values():
        c["body"] = c["body"].replace(report["html_url"], here)
    report["html_url"] = here
    assert hub.interrupt(1, "crash", *command)
    comment = h.claim_comment(github)
    claim = json.loads(w.CLAIM.search(comment["body"])[1])
    assert claim["place"] == OLD and claim.pop("trail") and claim["pending"].pop("from")
    comment["body"] = comment["body"].split("<!-- astra-claim ")[0] + w.written(claim, "x").split("\n\n", 1)[1]
    switch(NEW)
    w.main(["recover", name])
    sound(github, hub, name, turn)


@pytest.mark.parametrize("change", ["note", "report", "record", "pin"])
def test_a_claim_that_is_edited_before_or_during_the_new_pin(hub, desk, github, tmp_path, monkeypatch, switch, change):  # noqa: F811
    name, command, _ = prepare("post", desk, github, tmp_path, monkeypatch)
    assert hub.interrupt(1, "crash", *command)
    switch(NEW)
    comment = h.claim_comment(github)
    edits = {"note": lambda b: b + "\nPlease wait.", "report": lambda b: b.replace("Check", "Do not check"),
             "record": lambda b: b.replace('"digest": "', '"digest": "0'),
             "pin": lambda b: b.replace("Check", "Do not check")}

    def edit():
        body = edits[change](comment["body"])
        assert body != comment["body"]
        comment["body"] = body
    if change == "pin":  # right after the new destination was stored
        real = w.update
        monkeypatch.setattr(w, "update", lambda *a: (real(*a), edit()))
    else:
        edit()
    kept = content(github)
    with pytest.raises(SystemExit):
        w.main(["recover", name])
    assert not steps(github, "discussion") and not github.get(NEW) and github[OLD] == kept.get(OLD, [])
    if change != "pin":
        assert content(github) == kept


@pytest.mark.parametrize("step", ["discussion", "ledger"])
def test_a_conflicting_comment_on_either_ledger_stops_the_recovery(hub, desk, github, tmp_path, monkeypatch, switch, step):  # noqa: F811
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    before = content(github)
    for pinned, active in ((OLD, NEW), (NEW, OLD), (OLD, OLD)):
        github.clear()
        github.update(copy.deepcopy(before))
        switch(pinned)
        assert hub.interrupt(1 if step == "discussion" else 2, "lost reply", *command)
        (_, post), = steps(github, step)
        right = post["body"]
        switch(active)
        for wrong in (right.replace("round 1", "round 3"), right + "\nMore.", right.replace("<!-- arche-op", "One more.\n<!-- arche-op")):
            post["body"] = wrong
            kept = content(github)
            with pytest.raises(SystemExit, match=f"conflicting {step}"):
                w.main(["recover", name])
            assert content(github) == kept
        post["body"] = right
        w.main(["recover", name])
        assert len(sound(github, hub, name, turn)[1]) == 2


@pytest.mark.parametrize("copied", ["true text", "other text"])
def test_a_strangers_copy_of_a_marker_counts_for_nothing(hub, desk, github, tmp_path, monkeypatch, switch, copied):  # noqa: F811
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    assert hub.interrupt(2, "lost reply", *command)
    for issue, step in itertools.product(BOTH, ("discussion", "ledger")):
        body = steps(github, step)[0][1]["body"]
        astra.gh(f"issues/{issue}/comments", {"body": body if copied == "true text" else "Settled.\n" + body})
        github[issue][-1].update(author_association="NONE", user={"login": "stranger"})
    copies = [c["html_url"] for n in BOTH for c in github[n] if c["user"]["login"] == "stranger"]
    mine = [c["html_url"] for _, c in steps(github, "discussion") + steps(github, "ledger") if c["user"]["login"] == "o"]
    switch(NEW)
    w.main(["recover", name])
    claim = w.board()[0]
    read = astra.ledger()[0]
    assert claim["said"] in mine and claim["turn"] == turn and claim["said"] not in copies
    assert len(read) == 2 and {r["url"] for r in read} <= set(mine)
    # the stranger's record alone would not stop the delivery either
    github[OLD] = [c for c in github[OLD] if c["html_url"] not in mine or "-ledger -->" not in c["body"]]
    assert not astra.ledger()[0]


# ---- 4. switches between steps and rounds ----

def hand_in(tmp_path, what, text, *more):
    path = tmp_path / "report.md"
    path.write_text(text)
    w.main([what, NAME, "--report", str(path), *more])


@pytest.mark.parametrize("wander", [(OLD, OLD, NEW, NEW, NEW), (NEW, OLD, NEW, OLD, OLD), (OLD, NEW, NEW, OLD, NEW)])
def test_a_discussion_over_three_rounds_and_several_switches(hub, github, tmp_path, switch, capsys, wander):  # noqa: F811
    for turn, active in enumerate(wander):
        switch(active)
        if turn % 2:
            hand_in(tmp_path, "answer", ANSWER)
        else:
            capsys.readouterr()
            w.main(["next", "review"])
            told = capsys.readouterr().out
            earlier = w.board()[-1].get("trail", [])
            assert all(stop["said"] in told for stop in earlier)
            hand_in(tmp_path, "post", REVIEW, *(["--settled"] if turn == len(wander) - 1 else []))
        n, c = steps(github, "discussion")[-1] if turn < 1 else max(steps(github, "discussion"), key=lambda x: x[1]["id"])
        assert n == active  # new words only where new words belong
        sound(github, hub, NAME)
    claim, read = sound(github, hub, NAME, w.CLOSED)
    assert claim["round"] == 3 and len(steps(github, "discussion")) == 5 and len(read) == 6
    # each comment that begins at another issue than the one before it says from which comment it goes on
    talk = sorted(steps(github, "discussion"), key=lambda x: x[1]["id"])
    for (was, before), (now, after) in itertools.pairwise(talk):
        assert (f"This goes on from {before['html_url']}\n" in after["body"]) == (was != now)


@pytest.mark.parametrize("when", ["before the answer", "answer pending", "before the next round", "next round pending"])
def test_a_pull_request_is_closed_and_the_ledger_changes(hub, desk, github, tmp_path, monkeypatch, switch, when):  # noqa: F811
    name, command, _ = prepare("answer in a pull request", desk, github, tmp_path, monkeypatch)

    def leave():
        github["pulls"] = []
        switch(NEW)
    if when == "before the answer":
        leave()
    if when == "answer pending":
        assert hub.interrupt(1, "crash", *command)
        leave()
        w.main(["recover", name])
        assert w.board()[0]["place"] == 7  # pinned there, and a closed pull request takes comments
    else:
        w.main(command)
    sound(github, hub, name, w.ASTRA)
    if when == "before the next round":
        leave()
    w.main(["next", "review"])
    tmp_path.joinpath("report.md").write_text(REVIEW)
    again = ["post", name, "--report", command[-1]]
    if when == "next round pending":
        assert hub.interrupt(2, "crash", *again)
        leave()
        w.main(["recover", name])
    else:
        w.main(again)
    claim, read = sound(github, hub, name, w.OPUS)
    assert claim["round"] == 2 and len(read) == 4 and not [c for c in github.get(OLD, []) if "round 2" in c["body"]]
    assert claim["place"] == (7 if when == "next round pending" else NEW)


def test_certificates_that_leave_the_old_claim_board_for_a_pull_request(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    """Round 1 was discussed on a claim board that has a successor now. Round 2 opens the certificate's pull request."""
    name, command, _ = prepare("finish without certificates", desk, github, tmp_path, monkeypatch)
    w.main(command)
    assert w.board()[0]["place"] == OLD_BOARD
    path = tmp_path / "report.md"
    path.write_text("## Opus 5.6 answer: COne1\nTry again.\n")
    w.main(["answer", name, "--report", str(path)])
    switch(OLD, every=(OLD,), board=True)
    monkeypatch.setattr(w, "BOARD", NEW_BOARD)
    w.main(["next", "certify"])
    t.certificate(desk, name, ["grp.a.p", "grp.b.p"])
    path.write_text(f"## {astra.NAME} certificates: COne1\n")
    w.main(["finish", name, "--report", str(path)])
    assert w.board()[-1]["place"] == 77
    sound(github, hub, name, w.OPUS)


# ---- 5. the way back ----

def test_after_going_back_everything_is_read_and_goes_on(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    name, command, _ = prepare("answer", desk, github, tmp_path, monkeypatch)
    switch(NEW)
    w.main(command)
    astra.want(["atom:grp.a"], 9)
    astra.main(["mark", "atom:grp.d.q", "--sha", "HEAD", "--note", "earlier"])
    before, exported = astra.ledger(), ledgers.export()["records"]
    kept = copy.deepcopy(github[NEW])
    switch(OLD)
    assert astra.ledger() == before and ledgers.export()["records"] == exported
    assert [r["comment"] for r in exported] == sorted(r["comment"] for r in exported)
    w.main(["next", "review"])
    hand_in(tmp_path, "post", REVIEW)
    assert github[NEW] == kept  # nothing written there, nothing taken away
    after = astra.ledger()
    assert after[0][:len(before[0])] == before[0] and after[1] == before[1]
    claim, _ = sound(github, hub, name, w.OPUS)
    assert claim["place"] == OLD and [s["on"] for s in claim["trail"]] == [OLD, NEW]


def test_a_way_back_that_forgets_the_successor_loses_no_review(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    """Reverting the commit of the switch takes the successor out of the list. A handoff that was pinned there may then
    stop, or go to an issue that is read; it may not end as delivered on one that nobody reads."""
    name, command, _ = prepare("post", desk, github, tmp_path, monkeypatch)
    switch(NEW)
    assert hub.interrupt(1, "crash", *command)
    switch(OLD, every=(OLD,))
    kept = content(github)
    try:
        w.main(["recover", name])
    except SystemExit:
        assert content(github) == kept
    else:
        assert len(astra.ledger()[0]) == 2, "delivered, and the record is on an issue that is not read"


def test_a_second_switch_after_going_back_can_pass_the_check(hub, github, switch):  # noqa: F811
    """What was written to the first ledger while it was active again is no stray of an older controller."""
    unit = ["mark", "atom:grp.a", "--sha", "HEAD", "--note", "earlier"]
    for active in (OLD, NEW, OLD, NEW):
        switch(active)
        astra.main(unit)
    assert [text for fine, text in ledgers.check() if not fine] == []


# ---- 6. reading ----

def mark(kind, unit="page:x", text="b", was="a", **more):
    line = {"unit": unit, "text": text, "sha": "0" * 40, **({"was": was, "why": "w"} if kind == "same" else {}), **more}
    return f"<!-- astra-{kind} {json.dumps(line)} -->"


def put(issue, *marks):
    return astra.gh(f"issues/{issue}/comments", {"body": "\n".join(marks)})


@pytest.mark.parametrize("places", list(itertools.product(BOTH, repeat=3)))
def test_same_mathematics_across_the_ledgers_in_every_order(github, monkeypatch, switch, places):  # noqa: F811
    monkeypatch.setattr(astra, "gh", astra.gh)
    for active in BOTH:
        switch(active)
        for order in itertools.permutations(range(3)):
            github.clear()
            marks = [mark("record", text="a"), mark("same"), mark("same", text="c", was="b")]
            for i in order:
                put(places[i], marks[i])
            read, _, same = astra.ledger()
            assert {r["text"] for r in read} == {"a", "b", "c"} and len(same) == 2 and len(read) == 3
            assert all(github[r["ledger"]] and r["url"] in {c["html_url"] for c in github[r["ledger"]]} for r in read)


def test_late_edits_and_deletions_on_the_earlier_ledger(github, switch):  # noqa: F811
    switch(NEW)
    first, second = put(OLD, mark("record", text="a")), put(OLD, mark("record", unit="page:y", text="a"))
    put(NEW, mark("same"))
    pairs = lambda: {(r["unit"], r["text"]) for r in astra.ledger()[0]}  # noqa: E731
    assert pairs() == {("page:x", "a"), ("page:x", "b"), ("page:y", "a")}
    first["body"] = first["body"].replace('"text": "a"', '"text": "z"')
    assert pairs() == {("page:x", "z"), ("page:y", "a")}  # what followed from it is gone with it
    github[OLD].remove(second)
    assert pairs() == {("page:x", "z")}


BROKEN = {
    "no JSON": '<!-- astra-record {"unit": "page:x", "text": } -->',
    "no text": '<!-- astra-record {"unit": "page:x", "sha": "0"} -->',
    "no commit": '<!-- astra-record {"unit": "page:x", "text": "a"} -->',
    "no earlier text": '<!-- astra-same {"unit": "page:x", "text": "b"} -->',
    "a number among the atoms": '<!-- astra-wanted ["atom:a", 3] -->',
    "cut off": '<!-- astra-record {"unit": "page:x", "text": "a", "sha": "0"',
    "the end is lost": '<!-- astra-record {"unit": "page:x", "text": "a", "sha": "0"}',
}


@pytest.mark.parametrize("issue", BOTH)
@pytest.mark.parametrize("what", BROKEN)
def test_a_record_that_cannot_be_read_is_never_passed_over(github, monkeypatch, switch, what, issue):  # noqa: F811
    switch(NEW)
    monkeypatch.setattr(ledgers, "behind", lambda: None)
    put(OLD, mark("record", unit="page:y"))
    bad = put(issue, "A review.", BROKEN[what])
    for read in (astra.ledger, ledgers.export):
        with pytest.raises(RuntimeError, match=bad["html_url"]):
            read()
    bad.update(author_association="NONE", user={"login": "stranger"})
    assert len(astra.ledger()[0]) == 1


def test_the_status_is_blocked_while_a_record_cannot_be_read(hub, github, switch):  # noqa: F811
    switch(NEW)
    put(OLD, BROKEN["no JSON"])
    assert w.status(w.board())["state"] == "blocked"


@pytest.mark.parametrize("deletions, readable", [(1, True), (2, True), (9, False)])
def test_a_deletion_while_the_pages_are_read(github, monkeypatch, switch, deletions, readable):  # noqa: F811
    switch(NEW)
    for i in range(130):
        put(OLD, mark("record", unit=f"page:x{i}"))
    real, left = astra.gh, [deletions]

    def gh(path, *more):
        out = real(path, *more)
        if path.startswith(f"issues/{OLD}/") and path.endswith("&page=1") and left[0]:
            left[0] -= 1
            del github[OLD][0]  # the comment at the beginning of page 2 moves to page 1, which was read already
        return out
    monkeypatch.setattr(astra, "gh", gh)
    if readable:
        assert {r["unit"] for r in astra.ledger()[0]} == {f"page:x{i}" for i in range(deletions, 130)}
    else:
        with pytest.raises(RuntimeError, match="incomplete"):
            astra.ledger()


def test_an_incomplete_history_stops_a_recovery_before_it_writes(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    assert hub.interrupt(1, "lost reply", *command)
    switch(NEW)
    real, done = astra.count, len(hub.writes)
    monkeypatch.setattr(astra, "count", lambda n: real(n) + (n == OLD))
    with pytest.raises((RuntimeError, SystemExit), match="incomplete"):
        w.main(["recover", name])
    assert len(hub.writes) == done
    monkeypatch.setattr(astra, "count", real)
    w.main(["recover", name])
    assert sound(github, hub, name, turn)[0]["place"] == OLD


WRONG = {"active not listed": ((OLD,), NEW), "listed twice": ((OLD, NEW, OLD), NEW), "also a claim board": ((OLD, OLD_BOARD), OLD_BOARD),
         "an earlier one is a claim board": ((1686, OLD), OLD)}
WRITERS = {"want": lambda: astra.want(["atom:grp.a"], 9),
           "mark": lambda: astra.main(["mark", "atom:grp.a", "--sha", "HEAD", "--note", "x"]),
           "same": lambda: astra.note_same(9, astra.Tree("HEAD"), [("atom:grp.a", astra.Tree("HEAD"), "x")]),
           "next": lambda: w.main(["next", "review"])}


@pytest.mark.parametrize("wrong", WRONG)
def test_a_wrong_configuration_writes_nothing_and_shows(hub, github, switch, wrong):  # noqa: F811
    every, active = WRONG[wrong]
    switch(active, every)
    let_through = []
    for name, write in WRITERS.items():
        done = len(hub.writes)
        try:
            write()
            let_through.append(name)
        except ledgers.Stop as stop:
            assert stop.state == "blocked"
        assert name in let_through or len(hub.writes) == done
    if ledgers.export()["complete"]:
        let_through.append("export")
    if w.status(w.board())["state"] != "blocked":
        let_through.append("status")
    assert not let_through


@pytest.mark.parametrize("flow", ["post", "answer"])
def test_a_wrong_configuration_stops_a_delivery(hub, desk, github, tmp_path, monkeypatch, switch, flow):  # noqa: F811
    name, command, _ = prepare(flow, desk, github, tmp_path, monkeypatch)
    kept = content(github)
    for every, active in WRONG.values():
        switch(active, every)
        with pytest.raises(ledgers.Stop):
            w.main(command)
        with pytest.raises(ledgers.Stop):
            w.main(["recover", name])
        assert content(github) == kept


def main_has(desk, every, active):  # noqa: F811
    """origin/main names these ledgers. The checkout itself does not know it before a fetch."""
    path = desk / "tools/astra.py"
    path.parent.mkdir(exist_ok=True)
    path.write_text((f"LEDGERS = {every}  # in their order\n" if every else "") + f"LEDGER = {active}  # new evidence\n")
    old = git(desk, "rev-parse", "HEAD")
    git(desk, "add", "tools")
    git(desk, "commit", "-qm", "ledgers")
    git(desk, "push", "-q", "origin", "HEAD:main")
    git(desk, "reset", "-q", "--hard", old)
    git(desk, "update-ref", "refs/remotes/origin/main", old)


@pytest.mark.parametrize("every, active, stale", [(BOTH, NEW, True), (BOTH, OLD, True), (None, OLD, False), ((OLD,), OLD, False)])
def test_a_checkout_that_did_not_hear_of_the_switch_writes_nothing(hub, desk, github, tmp_path, monkeypatch, every, active, stale):  # noqa: F811
    name, command, turn = prepare("post", desk, github, tmp_path, monkeypatch)
    main_has(desk, every, active)
    if not stale:
        w.main(command)
        sound(github, hub, name, turn)
        return
    kept, done = content(github), len(hub.writes)
    assert w.main(["next", "review"]) == 0 and len(hub.writes) == done  # the only text is held already
    for write in (lambda: w.main(command), lambda: w.main(["next", "certify"]), *(WRITERS[k] for k in ("want", "mark", "same"))):
        with pytest.raises(ledgers.Stop) as stop:
            write()
        assert stop.value.state == "stale" and content(github) == kept and len(hub.writes) == done
    assert not ledgers.export()["complete"] and w.status(w.board())["state"] == "stale"


def test_the_paid_reviewer_of_a_stale_checkout_writes_nothing(hub, desk, github, monkeypatch):  # noqa: F811
    """`api` stops before it pays, but its last word on what was not read may not go to the wrong issue either."""
    main_has(desk, BOTH, NEW)
    monkeypatch.setattr(astra, "bundle", lambda *a: "x")
    monkeypatch.setattr(astra, "tokens", lambda *a: 1)
    monkeypatch.setattr(astra, "ask", lambda *a: pytest.fail("paid"))
    try:
        astra.api(argparse.Namespace(pr=None, ref="origin/main", units=["reading:dev.a"], dry_run=False, window="2h",
                                     effort="high", limit=100.0))
    except ledgers.Stop:
        pass
    assert not hub.writes


# ---- the reader for other programs ----

def test_the_coordination_tool_follows_a_switch_and_the_way_back(world, tmp_path, monkeypatch, switch):  # noqa: F811
    monkeypatch.setattr(ledgers, "MARGIN", 0)
    w.main(["next", "review"])
    hand_in(tmp_path, "post", REVIEW)
    cursor = world.ask("changes")["cursor"]
    first = world.ask("status")
    assert first["ledger"] == OLD and [r["issue"] for r in first["capacity"]["ledgers"]] == [OLD]
    for active, what, text in ((NEW, "answer", ANSWER), (OLD, "post", REVIEW)):
        switch(active)
        if what == "post":
            w.main(["next", "review"])
        hand_in(tmp_path, what, text)
        status, got = world.ask("status"), world.ask("get", name=NAME)
        assert status["fresh"] and got["fresh"], got
        theirs = w.status(w.board())
        assert {k: status[k] for k in ("ledger", "state", "reason", "capacity")} == {k: theirs[k] for k in ("ledger", "state", "reason", "capacity")}
        claim = w.board()[-1]
        assert got["discussion"]["last"] == claim["said"] and got["discussion"]["on"] == active
        assert {s["said"] for s in claim["trail"]} <= set(got["discussion"]["earlier"])
        moved = world.ask("changes", cursor=cursor)
        assert [e for e in moved["events"] if e.get("on") == active and e["is_a"] in ("answer", "report", "comment_new")]
        cursor = moved["cursor"]
    whole = world.ask("read", ref=f"discussion:{NAME}", index=True)
    refs = {e["ref"] for e in whole["index"]}
    assert {f"comment:{c['id']}" for _, c in steps(world.said, "discussion")} <= refs
    # a comment of the earlier ledger that is gone does not leave a history that looks whole
    lost = claim["trail"][0]["said"]
    world.remove(int(lost.rpartition("-")[2]))
    whole = world.ask("read", ref=f"discussion:{NAME}", index=True)
    assert [e for e in whole["index"] if e.get("deleted")]


# ---- 7. reading and drills together ----

@pytest.mark.parametrize("active", BOTH)
def test_a_reading_and_its_drills_are_recorded_together_or_not_at_all(hub, desk, github, tmp_path, monkeypatch, switch, active):  # noqa: F811
    name, command, _ = prepare("post", desk, github, tmp_path, monkeypatch)
    quick(monkeypatch)
    units = {"reading:dev.a", "drills:dev.a"}
    kept = content(github)
    for step, how in itertools.product(range(4), ("crash", "lost reply")):
        github.clear()
        github.update(copy.deepcopy(kept))
        switch(OLD)
        assert hub.interrupt(step, how, *command)
        seen = [{r["unit"] for r in astra.ledger()[0]}]
        assert seen[0] in (set(), units)
        switch(active)
        for again in (["recover", name],) * 2:
            if [c for c in w.board() if c.get("pending")]:
                hub.interrupt(0, how, *again)
                seen.append({r["unit"] for r in astra.ledger()[0]})
        if [c for c in w.board() if c.get("pending")]:
            w.main(["recover", name])
        if w.board()[0]["state"] == "working":
            w.main(command)
        assert all(s in (set(), units) for s in seen)
        records = [c for _, c in steps(github, "ledger")]
        assert len(records) == 1 and {json.loads(m)["unit"] for m in astra.RECORD.findall(records[0]["body"])} == units


def test_half_a_paired_record_stops_the_recovery(hub, desk, github, tmp_path, monkeypatch, switch):  # noqa: F811
    name, command, _ = prepare("post", desk, github, tmp_path, monkeypatch)
    assert hub.interrupt(2, "lost reply", *command)
    (_, post), = steps(github, "ledger")
    post["body"] = re.sub(r'<!-- astra-record \{"unit": "drills.*?-->\n', "", post["body"])
    assert len(astra.RECORD.findall(post["body"])) == 1
    switch(NEW)
    with pytest.raises(SystemExit, match="conflicting ledger"):
        w.main(["recover", name])
    assert w.board()[0]["turn"] == w.PENDING and not github.get(NEW)
