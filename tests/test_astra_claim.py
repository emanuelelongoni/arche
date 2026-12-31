"""Synthetic controller failures. All Git operations use private local repositories."""
import datetime
import json
import subprocess
import sys

import pytest

from test_astra_work import astra, controller, desk, git, github, w  # noqa: F401
import sol_work


def reader_claim(name="ReadDemo1"):
    return dict(name=name, kind="review", state="working", units=["reading:dev.a", "drills:dev.a"],
                lane="overnight-474", shas={"reading:dev.a": "a" * 40, "drills:dev.a": "a" * 40},
                at=w.now().isoformat(), place=astra.LEDGER)


@pytest.mark.parametrize("observe", [lambda rows: [], lambda rows: [dict(rows[-1], place=7)], lambda rows: rows + rows])
def test_missing_or_changed_claim_is_never_used_or_deleted(desk, github, monkeypatch, observe):
    actual = w.board
    monkeypatch.setattr(w, "board", lambda: observe(actual()) if github.get(w.BOARD) else actual())
    with pytest.raises(SystemExit, match="cannot confirm"):
        w.take(reader_claim())
    assert len(actual()) == 1 and w.intent().exists()


@pytest.mark.parametrize("change", ["pending", "closed", "sha", "assignment", "answered", "missing", "same"])
def test_verify_the_predecessor_before_and_after_a_followup(desk, github, monkeypatch, change):
    prior = dict(reader_claim(), state="done", turn=w.ASTRA, said="https://x/1", round=2, attempt="9" * 32)
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(prior, "previous")})
    claims = w.board()
    claim = dict(w.again(claims[0], round=3), state="working", at=w.now().isoformat())
    assert "attempt" not in claim
    changes = {"pending": dict(turn=w.PENDING, pending={"phase": "answer"}), "closed": dict(turn=w.CLOSED),
               "sha": dict(shas={"reading:dev.a": "b" * 40}), "assignment": dict(assignment_sha="c" * 40),
               "answered": dict(said="https://x/2"), "missing": {}, "same": {}}
    revised = prior | changes[change]
    if change != "same":
        assert w.review_conflict(claim, [] if change == "missing" else [dict(claims[0], **changes[change])])
    def changed_after_post(seconds):
        if change == "missing":
            github[w.BOARD].pop(0)
        else:
            github[w.BOARD][0]["body"] = w.written(revised, "prior")
    monkeypatch.setattr(w.time, "sleep", changed_after_post)
    if change == "same":
        assert w.take(claim, selected=claims)
        assert not w.intent().exists() and w.held(claim["name"]) == claim
    else:
        with pytest.raises(SystemExit, match="predecessor"):
            w.take(claim, selected=claims)
        assert w.intent().exists()
    assert len(w.board()) == (1 if change == "missing" else 2)


def test_change_since_selection_prevents_post(desk, github):
    prior = dict(reader_claim(), state="done", turn=w.ASTRA)
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(prior, "previous")})
    claims = w.board()
    github[w.BOARD][0]["body"] = w.written(dict(prior, turn=w.CLOSED), "settled")
    claim = dict(w.again(claims[0], round=2), state="working", at=w.now().isoformat())
    with pytest.raises(SystemExit, match="changed"):
        w.take(claim, selected=claims)
    assert len(w.board()) == 1 and not w.intent().exists()


def test_shared_review_preserves_parent_and_drill_exclusion(desk, github):
    parent = dict(reader_claim("ReadParent"), units=["reading:dev.a"], comment=1)
    assert w.review_conflict(dict(reader_claim(), units=["drills:dev.a"]), [parent])
    assert w.review_conflict(dict(reader_claim(), units=["reading:dev.a"]), [dict(parent, units=["drills:dev.a"])])


@pytest.mark.parametrize("change", ["missing", "altered", "duplicate", "expired", "superseded", "clean"])
def test_interrupted_claim_uses_local_journal_without_reposting(desk, github, monkeypatch, change):
    gh = astra.gh

    def lose_ack(path, body=None, method=None):
        result = gh(path, body, method)
        if body:
            raise RuntimeError("lost acknowledgement")
        return result

    monkeypatch.setattr(astra, "gh", lose_ack)
    with pytest.raises(RuntimeError, match="lost acknowledgement"):
        w.take(reader_claim(), selected=[])
    monkeypatch.setattr(astra, "gh", gh)
    assert w.status(w.board())["unconfirmed_claim"]
    with pytest.raises(SystemExit, match="unresolved"):
        w.main(["next", "review"])
    row = github[w.BOARD][0]
    if change == "missing":
        github[w.BOARD].clear()
    elif change == "altered":
        row["body"] = w.written(dict(w.board()[0], place=7), "changed")
    elif change == "duplicate":
        gh(f"issues/{w.BOARD}/comments", {"body": row["body"]})
    elif change == "expired":
        later = w.now() + datetime.timedelta(hours=4)
        monkeypatch.setattr(w, "now", lambda: later)
    elif change == "superseded":
        gh(f"issues/{w.BOARD}/comments", {"body": w.written(dict(reader_claim(), after=row["id"]), "next")})
    previous = json.dumps(github, sort_keys=True)
    if change == "clean":
        assert w.main(["reconcile-claim"]) == 0
        assert list(w.local_claims(w.board())) == w.board()
        assert not w.intent().exists()
        with pytest.raises(SystemExit, match="no unresolved"):
            w.main(["reconcile-claim"])
    else:
        with pytest.raises(SystemExit):
            w.main(["reconcile-claim"])
        assert w.intent().exists()
        assert not w.desk("ReadDemo1").exists()
    assert json.dumps(github, sort_keys=True) == previous


def test_receipt_rejects_replaced_sources_and_prevents_two_course_claims(desk, github, monkeypatch):
    claim = dict(reader_claim(), lane="courses")
    assert w.take(claim, selected=[])
    assert w.held(claim["name"]) == claim
    monkeypatch.setattr(w, "plan", lambda: {"lanes": {"courses": claim["units"]}, "skip": []})
    with pytest.raises(SystemExit, match="still holds"):
        w.main(["next", "--lane", "courses"])
    github[w.BOARD][0]["body"] = w.written(dict(claim, shas={}), "changed")
    with pytest.raises(SystemExit, match="assignment changed"):
        w.held(claim["name"])


def test_damaged_journal_blocks_new_work(desk, github):
    w.intent().parent.mkdir(parents=True, exist_ok=True)
    w.intent().write_text("{")
    with pytest.raises(SystemExit, match="damaged"):
        w.main(["reconcile-claim"])
    with pytest.raises(SystemExit, match="unresolved"):
        w.main(["next", "--lane", "courses"])
    assert not github


def publish(claim):
    return astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(claim, "record")})


@pytest.mark.parametrize("failure", ["error connecting", "(HTTP 403)", "(HTTP 429)", "(HTTP 502)"])
@pytest.mark.parametrize("method", ["POST", "DELETE", "PATCH"])
def test_claim_writes_are_single_attempts(monkeypatch, method, failure):
    calls = []

    def fail(*args, **kwargs):
        calls.append(args)
        return subprocess.CompletedProcess(args, 1, "", failure)

    monkeypatch.setattr(subprocess, "run", fail)
    monkeypatch.setattr(astra, "PAUSES", (0, 0))
    with pytest.raises(RuntimeError):
        if method == "POST":
            publish(reader_claim())
        else:
            astra.gh("issues/comments/17", None if method == "DELETE" else {"body": "change"}, method)
    assert len(calls) == 1


@pytest.mark.parametrize("step", ["before POST", "lost reply", "after acknowledgement", "receipt", "active"])
def test_claim_crash_windows(desk, github, monkeypatch, step):
    calls = []
    real, write = astra.gh, w.receipts.write

    def interrupt(path, body=None, method=None):
        if body:
            calls.append(path)
            assert w.intent().exists()
            if step == "before POST":
                raise RuntimeError(step)
        result = real(path, body, method)
        if body and step == "lost reply":
            raise RuntimeError(step)
        return result

    def crash(path, data):
        write(path, data)
        if ((step == "receipt" and path == w.desk("ReadDevA1")) or
                (step == "active" and path == w.receipts.active()) or
                (step == "after acknowledgement" and path == w.intent() and "comment" in data["claim"])):
            raise RuntimeError(step)

    with monkeypatch.context() as m:
        m.setattr(astra, "gh", interrupt)
        m.setattr(w.receipts, "write", crash)
        with pytest.raises(RuntimeError, match=step):
            w.main(["next", "review"])
    assert calls == [f"issues/{w.BOARD}/comments"]
    assert w.status(w.board())["unconfirmed_claim"] and not w.status(w.board())["resume"]
    before = json.dumps(github)
    with pytest.raises(SystemExit, match="unresolved"):
        w.main(["next", "certify"])
    with pytest.raises(SystemExit, match="unresolved"):
        w.main(["resume", "ReadDevA1"])
    if step == "before POST":
        with pytest.raises(SystemExit, match="no unique"):
            w.main(["reconcile-claim"])
        assert w.intent().exists() and not w.board()
    else:
        assert w.main(["reconcile-claim"]) == 0
        assert w.held("ReadDevA1") == w.board()[0]
        assert w.main(["resume", "ReadDevA1"]) == 0
        with pytest.raises(SystemExit, match="still holds"):
            w.main(["next", "certify"])
    assert json.dumps(github) == before


@pytest.mark.parametrize("fault", ["expired", "missing", "changed", "duplicate", "moved", "paused", "corrupt target",
                                   "partial", "renamed", "extra marker", "superseded", "stale listing"])
def test_acknowledged_claim_never_rebinds(desk, github, monkeypatch, fault):
    def interrupted(seconds):
        raise RuntimeError("interrupted")

    monkeypatch.setattr(w.time, "sleep", interrupted)
    with pytest.raises(RuntimeError, match="interrupted"):
        w.take(reader_claim())
    c, = w.board()
    row, = github[w.BOARD]
    path = w.desk(c["name"])
    if fault == "expired":
        later = w.now() + datetime.timedelta(hours=4)
        monkeypatch.setattr(w, "now", lambda: later)
    elif fault == "missing":
        github[w.BOARD].clear()
    elif fault == "changed":
        row["body"] = w.written(dict(c, shas={}), "different")
    elif fault == "duplicate":
        publish(c)
    elif fault == "moved":
        github[w.BOARD].clear()
        publish(c)
    elif fault == "paused":
        astra.gh(f"issues/{w.BOARD}/comments", {"body": "/arche pause"})
    elif fault == "corrupt target":
        path.write_text("{")
    elif fault == "partial":
        path.write_text(json.dumps({"comment": c["comment"]}))
    elif fault == "renamed":
        row["body"] = w.written(dict(c, name="Other"), "different")
    elif fault == "extra marker":
        row["body"] += "\n" + row["body"]
    elif fault == "superseded":
        publish(dict(reader_claim(), after=c["comment"]))
    else:
        stale = w.board()
        row["body"] = w.written(dict(c, lane="courses"), "different")
        monkeypatch.setattr(w, "board", lambda: stale)
    before = json.dumps(github)
    with pytest.raises(SystemExit):
        w.main(["reconcile-claim"])
    assert json.dumps(github) == before and w.intent().exists()


@pytest.mark.parametrize("fault", ["before", "after", "no-op", "success"])
def test_withdrawal_is_terminal_even_if_delete_fails(desk, github, monkeypatch, fault):
    calls, real = [], astra.gh

    def pause(seconds):
        real(f"issues/{w.BOARD}/comments", {"body": "/arche pause"})

    def interrupt(path, body=None, method=None):
        if body or method:
            calls.append(method or "POST")
        if method == "DELETE":
            if fault == "no-op":
                return None
            if fault == "before":
                raise RuntimeError("interrupted")
        result = real(path, body, method)
        if method == "DELETE" and fault == "after":
            raise RuntimeError("interrupted")
        return result

    monkeypatch.setattr(astra, "gh", interrupt)
    monkeypatch.setattr(w.time, "sleep", pause)
    with pytest.raises((RuntimeError, SystemExit)):
        w.main(["next", "review"])
    assert len(w.board()) == int(fault in ("before", "no-op"))
    assert w.intent().exists() == (fault != "success")
    if w.intent().exists():
        real(f"issues/{w.BOARD}/comments", {"body": "/arche resume"})
        with pytest.raises(SystemExit, match="withdrawal"):
            w.main(["reconcile-claim"])
    assert not w.desk("ReadDevA1").exists() and calls == ["POST", "DELETE"]


@pytest.mark.parametrize("fault", ["before", "after", "torn local", "modified"])
def test_interrupted_renewal_needs_exact_timestamp(desk, github, monkeypatch, fault):
    c = reader_claim()
    assert w.take(c)
    real, calls = astra.gh, []
    later = w.now() + datetime.timedelta(minutes=5)
    monkeypatch.setattr(w, "now", lambda: later)

    def interrupted(path, body=None, method=None):
        if method == "PATCH":
            calls.append(path)
            if fault == "before":
                raise RuntimeError("interrupted")
        result = real(path, body, method)
        if method == "PATCH" and fault in ("after", "modified"):
            raise RuntimeError("interrupted")
        return result

    with monkeypatch.context() as m:
        m.setattr(astra, "gh", interrupted)
        if fault == "torn local":
            m.setattr(w.receipts, "clear", lambda record: (_ for _ in ()).throw(RuntimeError("interrupted")))
        with pytest.raises(RuntimeError):
            w.main(["renew", c["name"]])
    assert len(calls) == 1
    if fault == "modified":
        github[w.BOARD][0]["body"] = w.written(dict(c, at=(later - datetime.timedelta(seconds=1)).isoformat()), "x")
    with pytest.raises(SystemExit, match="unresolved"):
        w.held(c["name"])
    if fault in ("after", "torn local"):
        w.main(["reconcile-claim"])
        assert w.held(c["name"])["at"] == later.isoformat(timespec="microseconds")
    else:
        with pytest.raises(SystemExit, match="no unique"):
            w.main(["reconcile-claim"])
        assert w.intent().exists()


def test_three_checkouts_cross_between_selection_and_post(desk, github, monkeypatch):
    # All three see an empty board before any POST. Interleave them at the
    # last possible point, with separate locks, git checkouts and receipts.
    real, calls = astra.gh, []

    def crossed(path, body=None, method=None):
        if body:
            here = len(calls)
            calls.append(astra.ROOT)
            if here < 2:
                controller(desk, here + 1)
                if here == 0:
                    with pytest.raises(SystemExit, match="conflict"):
                        w.main(["next", "certify"])
                else:
                    assert w.main(["next", "certify"]) == 0
                controller(desk, here)
        return real(path, body, method)

    with monkeypatch.context() as m:
        m.setattr(astra, "gh", crossed)
        with pytest.raises(SystemExit, match="conflict"):
            w.main(["next", "certify"])
    assert len(set(calls)) == 3 and len(w.board()) == 1
    for i in (0, 1):
        controller(desk, i)
        state = w.status(w.board())
        assert not state["unconfirmed_claim"] and not state["resume"] and not w.work().exists()
        assert w.main(["next", "certify"]) == 0  # an explicit new request
    assert len({c["name"] for c in w.board()}) == 3
    for i in range(3):
        controller(desk, i)
        mine, = w.status(w.board())["resume"]
        held = w.held(mine["name"])
        assert mine["kind"] == "certify" and held["units"] == mine["units"]
        assert held["comment"] == mine["comment"] and "attempt" not in mine
        assert w.main(["resume", mine["name"]]) == 0
        with pytest.raises(SystemExit, match="still holds"):
            w.main(["next", "review"])


def test_local_controller_lock_also_serializes_restart(desk, github):
    with w.receipts.locked():
        for args in (["next", "review"], ["reconcile-claim"], ["renew", "N"], ["resume", "N"]):
            with pytest.raises(SystemExit, match="another controller"):
                w.main(args)
    assert not github


@pytest.mark.parametrize("bad", ["missing", "partial", "board missing", "fields", "token", "time",
                                 "duplicate", "local duplicate", "lost marker", "duplicate key", "pending"])
def test_local_receipt_is_never_an_alternative_to_the_board(desk, github, bad):
    c = reader_claim()
    assert w.take(c)
    path = w.desk(c["name"])
    if bad == "missing":
        path.unlink()
    elif bad == "partial":
        path.write_text(json.dumps({"comment": c["comment"]}))
    elif bad == "board missing":
        github[w.BOARD].clear()
    elif bad == "fields":
        github[w.BOARD][0]["body"] = w.written(dict(c, lane="courses"), "changed")
    elif bad == "token":
        github[w.BOARD][0]["body"] = w.written(dict(c, attempt=None), "changed")
    elif bad == "time":
        github[w.BOARD][0]["body"] = w.written(dict(c, at="bad"), "changed")
    elif bad == "duplicate":
        publish(dict(c, name="Unrelated"))
    elif bad == "local duplicate":
        w.desk("Copy").write_bytes(path.read_bytes())
    elif bad == "lost marker":
        w.receipts.active().unlink()
    elif bad == "duplicate key":
        path.write_text('{"comment": 0, ' + path.read_text()[1:])
    else:
        github[w.BOARD][0]["body"] = w.written(dict(c, state="done", pending=dict(phase="discussion")), "pending")
    before = json.dumps(github)
    status = w.status(w.board())
    assert status.get("local_error") and not status["resume"]
    for args in (["renew", c["name"]], ["next", "review"], ["resume", c["name"]]):
        with pytest.raises(SystemExit):
            w.main(args)
    assert json.dumps(github) == before


@pytest.mark.parametrize("mode", ["exact", "mismatched", "comment only", "no units", "no pins", "bad attempt", "two"])
def test_upgrade_requires_a_full_unmodified_live_legacy_receipt(desk, github, mode):
    c = reader_claim()
    if mode == "no units":
        del c["units"]
    elif mode == "no pins":
        c["shas"] = {}
    elif mode == "bad attempt":
        c["attempt"] = ""
    publish(c)
    c, = w.board()
    path = w.desk(c["name"])
    path.parent.mkdir(parents=True)
    local = dict(c, lane="other") if mode == "mismatched" else c
    path.write_text(json.dumps(dict(comment=c["comment"]) if mode == "comment only" else local))
    if mode == "two":
        publish(dict(reader_claim("ReadOther1"), units=["atom:b"], shas={"atom:b": "b" * 40}))
        w.desk("ReadOther1").write_text(json.dumps(w.board()[-1]))
    if mode == "exact":
        assert w.held(c["name"]) == c
        assert w.main(["renew", c["name"]]) == 0
        assert w.held(c["name"])["attempt"] == w.board()[0]["attempt"]
    else:
        before = json.dumps(github)
        with pytest.raises(SystemExit):
            w.main(["renew", c["name"]])
        assert json.dumps(github) == before


@pytest.mark.parametrize("bad", ["missing", "changed", "duplicate", "sibling", "other half", "changed on disk"])
def test_restart_rechecks_two_source_return_and_siblings(desk, github, monkeypatch, bad):
    unit = "inquiry:dev.a"
    prior = dict(reader_claim(), state="done", turn=w.ASTRA, lane=w.DESK_LANE, units=[unit], shas={unit: "a" * 40},
                 assignment_sha="b" * 40, said="https://x/222", attempt="1" * 32)
    publish(prior)
    selected = w.board()
    c = dict(w.again(selected[0], round=2), state="working", at=w.now().isoformat())
    monkeypatch.setattr(w.time, "sleep", lambda _: (_ for _ in ()).throw(RuntimeError("lost")))
    with pytest.raises(RuntimeError):
        w.take(c, selected=selected)
    if bad == "missing":
        github[w.BOARD].pop(0)
    elif bad == "changed":
        github[w.BOARD][0]["body"] = w.written(dict(prior, assignment_sha="c" * 40), "prior")
    elif bad == "duplicate":
        publish(prior)
    elif bad == "sibling":
        publish(dict(c, attempt="2" * 32))
    elif bad == "other half":
        github[w.BOARD][1]["body"] = w.written(dict(c, shas={unit: "d" * 40}), "other")
    else:
        value = json.loads(w.intent().read_text())
        del value["claim"]["comment"]
        del value["claim"]["url"]
        w.intent().write_text(json.dumps(value))
    before = json.dumps(github)
    with pytest.raises(SystemExit):
        w.main(["reconcile-claim"])
    assert json.dumps(github) == before and not w.desk(c["name"]).exists()


@pytest.mark.parametrize("worker", ["Sol", "Astra"])
@pytest.mark.parametrize("fault", ["lost ack", "before worktree", "moved source", "branch appeared"])
def test_certificate_restart_requires_its_own_worktree(desk, github, monkeypatch, worker, fault):
    real = astra.gh
    monkeypatch.setattr(astra, "NAME", astra.NAME)  # sol_work sets this for its process

    def stop_after_post(path, body=None, method=None):
        result = real(path, body, method)
        if body:
            raise RuntimeError("interrupted")
        return result

    def run(action, *args):
        if worker == "Sol":
            monkeypatch.setattr(sys, "argv", ["sol_work.py", action, *args])
            return sol_work.main()
        return w.main([action, *args])

    if worker == "Sol":
        monkeypatch.setattr(w, "plan", lambda: dict(asked=[], skip=[], proofs_here=["grp.a.p", "grp.b.p"]))
    with monkeypatch.context() as m:
        if fault == "lost ack":
            m.setattr(astra, "gh", stop_after_post)
        else:
            m.setattr(w, "prepare", lambda _: (_ for _ in ()).throw(RuntimeError("interrupted")))
        with pytest.raises(RuntimeError):
            run("next", "proofs" if worker == "Sol" else "certify")
    c, = w.board()
    assert (c.get("sol_lane") == "proofs") == (worker == "Sol")
    if fault == "lost ack":
        assert w.main(["reconcile-claim"]) == 0
    assert not w.work().exists()
    with pytest.raises(SystemExit, match="not prepared"):
        run("save", c["name"])
    if fault == "moved source":
        git(desk, "commit", "--allow-empty", "-qm", "concurrent commit")
        git(desk, "push", "-q", "origin", "HEAD:" + c["start"])
    elif fault == "branch appeared":
        git(desk, "push", "-q", "origin", "HEAD:" + w.branch_of(c["name"]))
    if fault in ("moved source", "branch appeared"):
        with pytest.raises(SystemExit, match="changed|moved"):
            w.main(["resume", c["name"]])
        assert not w.work().exists() and w.board() == [c]
        return
    assert w.main(["resume", c["name"]]) == 0
    assert w.work_head() == git(desk, "rev-parse", "origin/" + c["start"])
    path = w.work() / w.FOLDER / c["name"] / "note"
    path.parent.mkdir(parents=True)
    path.write_text("local edits")
    assert w.main(["resume", c["name"]]) == 0 and path.read_text() == "local edits"
    assert run("save", c["name"]) == 0
    assert w.held(c["name"]) == w.board()[0]
    assert w.work_head() == git(desk, "rev-parse", "origin/" + w.branch_of(c["name"]))


@pytest.mark.parametrize("when", ["after POST", "before DELETE", "before commit"])
def test_damaged_journal_never_allows_another_write(desk, github, monkeypatch, when):
    real, calls = astra.gh, []

    def damaged(path, body=None, method=None):
        if body or method:
            calls.append(method or "POST")
        result = real(path, body, method)
        if body and when == "after POST":
            w.intent().write_text("{}")
        return result

    def interrupt(seconds):
        if when == "before DELETE":
            real(f"issues/{w.BOARD}/comments", {"body": "/arche pause"})
        w.intent().write_text("{}")

    monkeypatch.setattr(astra, "gh", damaged)
    monkeypatch.setattr(w.time, "sleep", interrupt)
    with pytest.raises(SystemExit, match="damaged"):
        w.take(reader_claim())
    assert calls == ["POST"] and len(w.board()) == 1
    assert w.intent().exists() and not w.desk("ReadDemo1").exists()


@pytest.mark.parametrize("fault", ["later claim", "changed", "duplicate", "stale listing", "expired"])
def test_race_before_renewal_never_patches_a_lost_claim(desk, github, monkeypatch, fault):
    c = reader_claim()
    assert w.take(c)
    original = w.held(c["name"])
    if fault == "later claim":
        publish(dict(c, after=c["comment"], attempt="4" * 32))
    elif fault == "duplicate":
        publish(c)
    elif fault == "expired":
        later = w.now() + datetime.timedelta(hours=4)
        monkeypatch.setattr(w, "now", lambda: later)
    else:
        snapshot = w.board()
        github[w.BOARD][0]["body"] = w.written(dict(c, lane="courses"), "changed")
        if fault == "stale listing":
            monkeypatch.setattr(w, "board", lambda: snapshot)
    before = json.dumps(github)
    with pytest.raises(SystemExit):
        w.renew(original.copy(), original)
    assert json.dumps(github) == before and not w.intent().exists()


def test_legacy_certificate_keeps_a_matching_worktree_and_unsaved_edits(desk, github):
    c = dict(name="Older1", kind="certify", start="main", units=["atom:grp.a.p"],
             state="working", at=w.now().isoformat())
    publish(c)
    c, = w.board()
    path = w.desk(c["name"])
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps(c))
    git(desk, "worktree", "add", "--detach", str(w.work()), "origin/main")
    note = w.work() / w.FOLDER / c["name"] / "note"
    note.parent.mkdir(parents=True)
    note.write_text("unsaved")
    assert w.main(["resume", c["name"]]) == 0
    assert note.read_text() == "unsaved"
    assert w.main(["save", c["name"]]) == 0
    assert w.held(c["name"])["attempt"] == w.board()[0]["attempt"]


def test_lost_push_ack_is_not_replayed(monkeypatch, desk, github):
    assert w.main(["next", "certify"]) == 0
    c, = w.board()
    note = w.work() / w.FOLDER / c["name"] / "note"
    note.parent.mkdir(parents=True)
    note.write_text("unsaved")
    real, pushes = subprocess.run, []

    def lose_ack(cmd, *args, **kwargs):
        result = real(cmd, *args, **kwargs)
        if cmd[:2] == ["git", "push"]:
            pushes.append(cmd)
            return subprocess.CompletedProcess(cmd, 1, "", "error connecting")
        return result

    monkeypatch.setattr(subprocess, "run", lose_ack)
    with pytest.raises(SystemExit):
        w.main(["save", c["name"]])
    with pytest.raises(SystemExit, match="worktree changed"):
        w.main(["save", c["name"]])
    assert len(pushes) == 1 and w.board() == [c]


@pytest.mark.parametrize("stage", ["confirm", "withdraw", "reconcile", "held"])
@pytest.mark.parametrize("edit", ["prefix", "suffix"])
def test_visible_edit_to_working_comment_stops_ownership_and_withdrawal(desk, github, monkeypatch, stage, edit):
    def change():
        row = github[w.BOARD][0]
        if edit == "prefix":
            row["body"] = "changed\n" + row["body"]
        else:
            row["body"] += "\nchanged"

    def interrupt(seconds):
        if stage == "reconcile":
            raise RuntimeError("interruption")
        if stage == "withdraw":
            astra.gh(f"issues/{w.BOARD}/comments", {"body": "/arche pause"})
        if stage != "held":
            change()

    monkeypatch.setattr(w.time, "sleep", interrupt)
    with pytest.raises(SystemExit, match="working comment edited"):
        if stage == "reconcile":
            with pytest.raises(RuntimeError):
                w.take(reader_claim())
            change()
            w.main(["reconcile-claim"])
        elif stage == "held":
            assert w.take(reader_claim())
            change()
            w.main(["renew", "ReadDemo1"])
        else:
            w.take(reader_claim())
    assert len(w.board()) == 1 and "changed" in github[w.BOARD][0]["body"]
    assert w.intent().exists() == (stage != "held")


def test_dangling_successor_keeps_the_withdrawal_unresolved(desk, github, monkeypatch):
    real = astra.gh
    monkeypatch.setattr(w.time, "sleep", lambda _: real(f"issues/{w.BOARD}/comments", {"body": "/arche pause"}))

    def race(path, body=None, method=None):
        if method == "DELETE":
            publish(dict(reader_claim("Later1"), after=w.board()[0]["comment"]))
        return real(path, body, method)

    monkeypatch.setattr(astra, "gh", race)
    with pytest.raises(SystemExit, match="withdrawal"):
        w.take(reader_claim())
    assert w.intent().exists() and [c["name"] for c in w.board()] == ["Later1"]


def test_foreign_detached_checkout_cannot_be_prepared_or_saved(desk, github, monkeypatch):
    with monkeypatch.context() as m:
        m.setattr(w, "prepare", lambda _: (_ for _ in ()).throw(RuntimeError("lost")))
        with pytest.raises(RuntimeError):
            w.main(["next", "certify"])
    c, = w.board()
    git(desk, "clone", "-q", "-b", "main", str(desk.parent / "remote.git"), str(w.work()))
    git(w.work(), "checkout", "-q", "--detach")
    git(w.work(), "commit", "--allow-empty", "-qm", "unrelated history")
    foreign = git(w.work(), "rev-parse", "HEAD")
    with pytest.raises(SystemExit, match="expected the certificate worktree"):
        w.main(["resume", c["name"]])
    with pytest.raises(SystemExit, match="not prepared"):
        w.main(["save", c["name"]])
    assert foreign == git(w.work(), "rev-parse", "HEAD")
    assert not git(desk, "ls-remote", "origin", "refs/heads/" + w.branch_of(c["name"]))


def test_duplicate_json_key_in_the_direct_receipt_stops_renewal(desk, github, monkeypatch):
    c = reader_claim()
    assert w.take(c)
    snapshot = w.board()
    monkeypatch.setattr(w, "board", lambda: snapshot)
    row, = github[w.BOARD]
    row["body"] = row["body"].replace('{"name":', '{"name": "other", "name":')
    before = json.dumps(github)
    with pytest.raises(SystemExit, match="ambiguous claim"):
        w.main(["renew", c["name"]])
    assert json.dumps(github) == before and not w.intent().exists()
