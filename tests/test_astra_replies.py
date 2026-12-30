"""Return-only intake. GitHub and all Git remotes are local test doubles."""
import datetime
import json

import pytest

from test_astra_claim import publish, reader_claim
from test_astra_work import astra, desk, git, github, w  # noqa: F401


def answer_link(place):
    kind = "issues" if place == astra.LEDGER else "pull"
    return f"https://github.com/{astra.REPO}/{kind}/{place}#issuecomment-42"


def skip_first_reads(monkeypatch):
    def forbidden(*args, **kwargs):
        pytest.fail("the return path must not scan or change the first-read queue")
    for obj, fn in [(w, "Library"), (w, "note_same"), (w, "to_certify"), (w, "to_review"),
                    (w, "uncertified"), (w, "by_hand"), (astra, "ledger"), (astra, "note_same"), (astra, "unchanged")]:
        monkeypatch.setattr(obj, fn, forbidden)


def test_returned_review_uses_same_pins_and_writers_notes_without_loading_library(desk, github, monkeypatch, capsys):
    skip_first_reads(monkeypatch)
    plan = {"lanes": {"courses": ["reading:dev.a"], "desk-276": []}, "skip": []}
    monkeypatch.setattr(w, "plan", lambda: plan)
    sha = git(desk, "rev-parse", "HEAD")
    (desk / w.NOTES / "author.md").write_text("Before reading #72, check the last example.")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "notes")
    git(desk, "push", "-q", "origin", "HEAD:main")
    git(desk, "push", "-q", "origin", sha + ":refs/heads/claude/write")
    github["pulls"] = [dict(id=7000, number=72, draft=False, head=dict(ref="claude/write", sha=sha,
                                                            repo=dict(full_name=astra.REPO)))]
    for lane in ["desk-276", "courses"]:
        prior = dict(reader_claim("Read" + lane.split("-")[0]), state="done", turn=w.ASTRA, lane=lane,
                     said=answer_link(astra.LEDGER), shas={"reading:dev.a": sha, "drills:dev.a": sha})
        if lane == "desk-276":
            prior.update(units=["reading:other"], shas={"reading:other": sha})
        astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(prior, "previous")})
    claims = w.board()
    assert w.reply("review", claims, plan, "courses") == w.choose("review", claims, None, plan, None, "courses")
    assert w.main(["next", "review", "--lane", "courses", "--replies-only"]) == 0
    printed = capsys.readouterr().out
    assert "author.md" in printed and "Round 2" in printed and sha in printed and "drills:dev.a" in printed
    assert "discussion:Readcourses --all --paced" in printed and "complete=true" in printed
    live = w.board()[-1]
    assert live["after"] == claims[1]["comment"] and live["round"] == 2 and live["shas"] == prior["shas"]
    assert live == w.held(live["name"])
    with pytest.raises(SystemExit, match="still holds"):
        w.main(["next", "--lane", "desk-276", "--replies-only"])


def test_no_return_stops_before_first_work_or_write(desk, github, monkeypatch, capsys):
    skip_first_reads(monkeypatch)
    monkeypatch.setattr(w, "plan", lambda: {"lanes": {"overnight-474": ["reading:dev.a"]}, "skip": []})
    for other in ({"turn": w.OPUS}, {"turn": w.CLOSED}, {"turn": w.PENDING, "pending": {"phase": "answer"}},
                  {"turn": w.ASTRA, "lane": "courses"}):
        c = dict(reader_claim(), state="done", **other)
        astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(c, "other")})
    w.board()  # the stub creates an empty list for the old issue on first read
    before = json.dumps(github)
    for args in (["review", "--lane", "overnight-474"], ["certify"]):
        assert w.main(["next", *args, "--replies-only"]) == 0
        assert "No returned assignments" in capsys.readouterr().out
    assert json.dumps(github) == before and not w.intent().exists()


@pytest.mark.parametrize("args", [[], ["review"], ["certify", "--wait"], ["certify", "--lane", "courses"]])
def test_bad_reply_selectors_fail_before_fetch(args, monkeypatch):
    monkeypatch.setattr(w, "refresh", lambda: pytest.fail("fetched"))
    with pytest.raises(SystemExit, match="replies-only"):
        w.main(["next", "--replies-only", *args])


def test_certificate_return_keeps_identity_checks_and_has_no_first_round_fallback(desk, github, monkeypatch, tmp_path):
    w.main(["next", "certify"])
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: COne1\ngrp.a.p and grp.b.p still open.\n")
    w.main(["finish", "COne1", "--report", str(report)])
    report.write_text("## Opus 5.6 answer: COne1\nRecheck.\n")
    w.main(["answer", "COne1", "--report", str(report)])
    skip_first_reads(monkeypatch)
    original, = w.board()
    identity, seen = w.certificate_identity, []

    def checked(claim, library, claims):
        seen.append((claim["after"], library))
        return identity(claim, library, claims)
    monkeypatch.setattr(w, "certificate_identity", checked)
    assert w.main(["next", "certify", "--replies-only"]) == 0
    assert seen == [(original["comment"], None)]
    assert w.held("COne1")["round"] == 2


def returned(desk, monkeypatch, **more):
    skip_first_reads(monkeypatch)
    sha = git(desk, "rev-parse", "HEAD")
    data = reader_claim()
    data.update(state="done", turn=w.ASTRA, said=answer_link(more.get("place", data["place"])),
                shas=dict.fromkeys(data["units"], sha))
    data.update(more)
    monkeypatch.setattr(w, "plan", lambda: {"lanes": {data["lane"]: data["units"]}, "skip": []})
    publish(data)
    return ["next", "--lane", data["lane"], "--replies-only"]


def refuses(github, args):
    w.board()
    before = json.dumps(github)
    with pytest.raises(SystemExit):
        w.main(args)
    assert json.dumps(github) == before
    assert not w.intent().exists() and not w.receipts.marker()


@pytest.mark.parametrize("bad", ["no units", "no commit", "deleted unit", "ref", "missing pin", "extra pin",
                                 "missing discussion", "wrong discussion", "missing assignment", "partial inquiry", "tag", "bad unit"])
def test_failed_return_stops_before_post_even_when_a_second_one_is_ready(desk, github, monkeypatch, bad):
    sha = git(desk, "rev-parse", "HEAD")
    a, b = reader_claim()["units"]
    changes = {
        "no units": dict(units=[], shas={}),
        "no commit": dict(shas={a: sha, b: "b" * 40}),
        "deleted unit": dict(units=[a, "drills:gone"], shas={a: sha, "drills:gone": sha}),
        "ref": dict(shas={a: sha, b: "origin/main"}),
        "missing pin": dict(shas={a: sha}),
        "extra pin": dict(shas={a: sha, b: sha, "reading:unrelated": sha}),
        "missing discussion": dict(said=""),
        "wrong discussion": dict(said=answer_link(99)),
        "missing assignment": dict(units=["inquiry:q"], shas={"inquiry:q": sha}, assignment_sha="b" * 40),
        "partial inquiry": dict(units=["inquiry:q"], shas={"inquiry:q": sha}, assignment_sha=sha),
        "bad unit": dict(units=["bad:unit"], shas={"bad:unit": sha}),
    }
    if bad == "tag":
        git(desk, "tag", "-a", "pin", "-m", "annotated tag")
        changes[bad] = dict(shas={a: sha, b: git(desk, "rev-parse", "pin")})
    args = returned(desk, monkeypatch, **changes[bad])
    publish(dict(reader_claim("Valid1"), state="done", turn=w.ASTRA, said="https://x/73",
                 units=["atom:grp.a"], shas={"atom:grp.a": sha}))
    refuses(github, args)


def test_two_source_return_uses_only_the_chapter_and_assignment_commits(desk, github, monkeypatch, capsys):
    unit, chapter, assignment = "inquiry:q", "library/inquiries/q/text.md", "library/inquiries/q.yaml"
    commits = []
    for path in (chapter, assignment):
        (desk / path).parent.mkdir(parents=True, exist_ok=True)
        (desk / path).write_text("source")
        git(desk, "add", path)
        git(desk, "commit", "-qm", "revision")
        commits.append(git(desk, "rev-parse", "HEAD"))
    args = returned(desk, monkeypatch, lane=w.DESK_LANE, units=[unit], shas={unit: commits[0]},
                    assignment_sha=commits[1])
    real, loaded = astra.Tree, []

    def tree(ref):
        loaded.append(ref)
        return real(ref)

    monkeypatch.setattr(astra, "Tree", tree)
    assert w.main(args) == 0
    assert loaded == commits
    printed = capsys.readouterr().out
    assert all(value in printed for value in [chapter, assignment, *commits])
    claim = w.held(w.board()[-1]["name"])
    assert [claim["shas"][unit], claim["assignment_sha"]] == commits
    assert claim["after"] == w.board()[0]["comment"]


def test_a_reserved_two_source_return_must_still_have_both_pins(desk, github, monkeypatch):
    path = "library/inquiries/q/text.md"
    (desk / path).parent.mkdir(parents=True)
    (desk / path).write_text("chapter")
    git(desk, "add", path)
    git(desk, "commit", "-qm", "chapter")
    unit = "inquiry:q"
    args = returned(desk, monkeypatch, lane=w.DESK_LANE, units=[unit], shas={unit: git(desk, "rev-parse", "HEAD")})
    monkeypatch.setattr(w, "plan", lambda: dict(lanes={w.DESK_LANE: [unit]}, inquiry_sources={unit: [8, 9]}, skip=[]))
    refuses(github, args)


def pull(number, branch, sha):
    return dict(number=number, state="open", draft=False,
                head=dict(ref=branch, repo=dict(full_name=astra.REPO), sha=sha),
                base=dict(ref="main", repo=dict(full_name=astra.REPO), sha=sha))


@pytest.mark.parametrize("kind", ["certify", "review"])
@pytest.mark.parametrize("fault", ["draft", "fork", "wrong number", "closed", "changed tip", "wrong repo", "missing"])
def test_pull_identity_checked_before_taking_a_reply(desk, github, monkeypatch, kind, fault):
    sha = git(desk, "rev-parse", "HEAD")
    if kind == "review":
        branch = "claude/write"
        args = returned(desk, monkeypatch, place=72)
    else:
        branch = w.branch_of("COne1")
        args = ["next", "certify", "--replies-only"]
        skip_first_reads(monkeypatch)
        publish(dict(kind=kind, name="COne1", start="main", units=["atom:grp.b.p"], state="done", turn=w.ASTRA,
                     place=72, said=answer_link(72), at=w.now().isoformat()))
    git(desk, "push", "-q", "origin", f"HEAD:refs/heads/{branch}")
    pr = pull(72, branch, sha)
    if fault == "draft":
        pr["draft"] = True
    elif fault == "fork":
        pr["head"]["repo"]["full_name"] = "other/fork"
    elif fault == "wrong number":
        pr["number"] = 73
    elif fault == "closed":
        pr["state"] = "closed"
    elif fault == "changed tip":
        pr["head"]["sha"] = "c" * 40
    elif fault == "wrong repo":
        pr["base"]["repo"]["full_name"] = "other/fork"
    else:
        pr = None
    real = astra.gh
    monkeypatch.setattr(astra, "gh", lambda path, *a, **kw: pr if path == "pulls/72" else real(path, *a, **kw))
    refuses(github, args)


def test_review_does_not_follow_the_moving_pr_tip(desk, github, monkeypatch, capsys):
    sha = git(desk, "rev-parse", "HEAD")
    args = returned(desk, monkeypatch, place=72)
    git(desk, "commit", "--allow-empty", "-qm", "newer")
    git(desk, "push", "-q", "origin", "HEAD:refs/heads/claude/write")
    tip = git(desk, "rev-parse", "HEAD")
    github["pulls"] = [pull(72, "claude/write", tip)]
    assert w.main(args) == 0
    assert set(w.board()[-1]["shas"].values()) == {sha}
    printed = capsys.readouterr().out
    assert sha in printed and tip not in printed


def test_notes_use_fetched_pr_revisions_and_include_the_assignment(desk, github, monkeypatch):
    head = git(desk, "rev-parse", "HEAD")
    git(desk, "commit", "--allow-empty", "-qm", "other")
    other = git(desk, "rev-parse", "HEAD")
    git(desk, "commit", "--allow-empty", "-qm", "assignment")
    assignment = git(desk, "rev-parse", "HEAD")
    refs = []
    for i, fetched in enumerate([head, head, head, head, head, other, head, assignment], 10):
        branch = ("codex" if i == 12 else "claude") + f"/branch-{i}"
        git(desk, "push", "-q", "origin", f"{fetched}:refs/heads/{branch}")
        refs.append(pull(i, branch, other if i == 16 else head if i == 15 else fetched))
        (desk / w.NOTES / f"note{i}.md").write_text(f"About #{i}.")
    refs[1]["draft"] = True
    refs[3]["head"]["repo"]["full_name"] = "other/fork"
    github["pulls"] = refs
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "notes")
    git(desk, "push", "-q", "origin", "HEAD:main")
    monkeypatch.setattr(w, "plan", lambda: {"skip": [14]})
    claim = dict(units=["inquiry:q"], shas={"inquiry:q": head}, assignment_sha=assignment)
    expected = [w.NOTES + f"/note{i}.md" for i in [10, 16, 17]]
    assert w.notes(claim, w.Library([14])) == expected
    monkeypatch.setattr(astra, "Tree", lambda *_: pytest.fail("unselected tree"))
    assert w.notes(claim, None) == expected


def test_order_follows_comment_ids_and_keeps_each_return_in_its_pool(desk, github):
    todo = {"lanes": {lane: [] for lane in ["courses", *w.SHARED_LANES]}}
    earlier = (w.now() - datetime.timedelta(hours=4)).isoformat()
    first = dict(reader_claim("Desk1"), lane="desk-276", state="done", turn=w.ASTRA, at=earlier,
                 said="https://x/1", round=2, attempt="9" * 32)
    for lane, name in [("desk-276", "Desk1"), ("courses", "Course1"), ("overnight-474", "Night1")]:
        astra.gh(f"issues/{w.BOARDS[0]}/comments", {"body": w.written(dict(first, name=name, lane=lane), "first")})
    claims = w.board()
    publish(dict(first, name="Desk2", round=1, attempt="1" * 32))
    publish(dict(first, round=3, after=claims[0]["comment"], attempt="2" * 32, said="https://x/2"))
    publish(dict(first, name="Desk3", round=1, attempt="3" * 32))
    claims = w.board()
    assert w.reply("review", claims, todo, "courses")["name"] == "Course1"
    assert w.reply("review", claims, todo, "overnight-474")["name"] == "Night1"
    assert w.reply("review", claims, todo)["name"] == "Course1"  # only this lane permits ordinary recovery
    assert w.reply("certify", claims, todo) is None
    for name in ("Desk2", "Desk1", "Desk3"):
        expected = w.reply("review", claims, todo, w.DESK_LANE)
        assert expected == w.choose("review", claims, None, todo, None, w.DESK_LANE)
        assert expected["name"] == name and "attempt" not in expected
        if name == "Desk1":
            assert expected["round"] == 4 and expected["said"] == "https://x/2"
        claims.append(dict(expected, state="working", comment=100 + len(claims), at=w.now().isoformat()))
    assert w.reply("review", claims, todo, w.DESK_LANE) is None


def test_empty_returns_do_not_reclaim_an_expired_assignment_or_probe_for_new_work(desk, github, monkeypatch, capsys):
    skip_first_reads(monkeypatch)
    earlier = (w.now() - datetime.timedelta(hours=5)).isoformat()
    publish(dict(reader_claim(), round=2, at=earlier))
    publish(dict(kind="certify", state="working", name="Cert1", units=["atom:grp.b.p"], start="main", at=earlier))
    monkeypatch.setattr(w, "plan", lambda: dict(lanes={"overnight-474": ["reading:dev.a"]}, skip=[],
                                                asked=[dict(name="Asked1", start="main")]))
    for obj, func in ((w, "may_push"), (w, "waiting"), (astra, "ledger"), (astra, "Tree"), (w, "take")):
        monkeypatch.setattr(obj, func, lambda *a, **kw: pytest.fail("unnecessary work"))
    for args in (["--lane", "overnight-474"], ["certify"]):
        assert w.main(["next", *args, "--replies-only"]) == 0
        assert "No returned assignments" in capsys.readouterr().out
    assert len(w.board()) == 2 and not w.intent().exists()


@pytest.mark.parametrize("reason", ["paused", "stale", "pending", "changed", "same drills", "in flight"])
def test_fast_path_uses_the_same_acquisition_guard(desk, github, monkeypatch, reason):
    args = returned(desk, monkeypatch)
    if reason == "paused":
        astra.gh(f"issues/{w.BOARDS[0]}/comments", {"body": "/arche pause"})
    elif reason == "stale":
        monkeypatch.setenv("ARCHE_GITHUB_STALE", "1")
    elif reason == "pending":
        c, = w.board()
        github[w.BOARD][0]["body"] = w.written(dict(c, pending=dict(phase="discussion")), "pending")
    elif reason == "same drills":
        publish(dict(reader_claim("Other1"), units=["drills:dev.a"], lane="courses"))
    elif reason == "in flight":
        w.receipts.start("take", reader_claim("Older1"), work=None)
    else:
        snapshot = w.board()
        github[w.BOARD][0]["body"] = w.written(dict(snapshot[0], turn=w.OPUS), "changed")
        monkeypatch.setattr(w, "board", lambda: snapshot)
    w.board()
    before = json.dumps(github)
    with pytest.raises(SystemExit):
        w.main(args)
    assert json.dumps(github) == before and not w.receipts.marker()
    assert w.intent().exists() == (reason == "in flight")


def test_certificate_continuation_verifies_live_refs_not_a_cached_base_tip(desk, github, monkeypatch):
    skip_first_reads(monkeypatch)
    branch = w.branch_of("COne1")
    old = git(desk, "rev-parse", "HEAD")
    git(desk, "push", "-q", "origin", f"HEAD:refs/heads/{branch}")
    git(desk, "commit", "--allow-empty", "-qm", "updated base")
    git(desk, "push", "-q", "origin", "HEAD:main")
    github["pulls"] = [pull(72, branch, old)]
    publish(dict(kind="certify", name="COne1", start="main", units=["atom:grp.b.p"], state="done", turn=w.ASTRA,
                 place=72, said=answer_link(72), at=w.now().isoformat(), sol_lane="proofs"))
    assert w.main(["next", "certify", "--replies-only"]) == 0
    assert w.held("COne1")["round"] == 2
    assert w.work_head() == git(desk, "rev-parse", "origin/main")
    assert w.held("COne1")["sol_lane"] == "proofs"


@pytest.mark.parametrize("event", ["lost response", "draft after post", "branch disappeared"])
def test_certificate_return_cannot_save_until_the_verified_worktree_exists(desk, github, monkeypatch, event):
    skip_first_reads(monkeypatch)
    branch = w.branch_of("COne1")
    git(desk, "push", "-q", "origin", f"HEAD:refs/heads/{branch}")
    sha = git(desk, "rev-parse", "HEAD")
    github["pulls"] = [pull(72, branch, sha)]
    publish(dict(kind="certify", name="COne1", start="main", units=["atom:grp.b.p"], state="done", turn=w.ASTRA,
                 place=72, said=answer_link(72), at=w.now().isoformat(), sol_lane="proofs"))
    real = astra.gh

    def interrupt(path, body=None, method=None):
        value = real(path, body, method)
        if body:
            if event == "lost response":
                raise RuntimeError("interrupted")
            if event == "draft after post":
                github["pulls"][0]["draft"] = True
            else:
                git(desk, "push", "-q", "origin", "--delete", branch)
        return value

    with monkeypatch.context() as m:
        m.setattr(astra, "gh", interrupt)
        with pytest.raises((SystemExit, RuntimeError)):
            w.main(["next", "certify", "--replies-only"])
    prior, mine = w.board()
    assert mine["after"] == prior["comment"] and mine["sol_lane"] == "proofs"
    assert not w.work().exists()
    if event == "lost response":
        assert w.main(["reconcile-claim"]) == 0
    with pytest.raises(SystemExit, match="not prepared"):
        w.main(["save", "COne1"])
    if event == "lost response":
        assert w.main(["resume", "COne1"]) == 0 and w.work_head() == sha
    else:
        with pytest.raises(SystemExit):
            w.main(["resume", "COne1"])
        assert not w.work().exists()
    assert w.board() == [prior, mine]
