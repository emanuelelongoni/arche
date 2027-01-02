"""tools/astra_work.py: pieces for sessions that work side by side. No network: GitHub and the remote are stand-ins."""
import datetime
import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import astra  # noqa: E402
import astra_work as w  # noqa: E402
import lean_accept  # noqa: E402


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", *args], check=True,
                          capture_output=True, text=True).stdout.strip()


def proof(name, statement, lesson, extra=""):
    return (f"id: {name}\nkind: proof\ncluster: c\nbody: x\nsource:\n  path: lessons/{lesson}.md\n"
            f"proves: {statement}\n{extra}")


@pytest.fixture
def desk(tmp_path, monkeypatch):
    """A checkout whose remote holds main and the integration branch."""
    remote, root = tmp_path / "remote.git", tmp_path / "desk"
    subprocess.run(["git", "init", "-q", "--bare", remote], check=True)
    subprocess.run(["git", "init", "-q", "-b", "main", root], check=True)
    files = {
        ".gitignore": "build/\nlean/.lake/\n",
        "library/developments/dev.a.md": "A reading.\n",
        "library/drills/dev.a.yaml": "piles: []\n",
        "library/atoms/c/grp.a.yaml": "id: grp.a\nkind: theorem\ncluster: c\n",
        "library/atoms/c/grp.a.p.yaml": proof("grp.a.p", "grp.a", "01-one"),
        "library/atoms/c/grp.b.p.yaml": proof("grp.b.p", "grp.b", "01-one"),
        "library/atoms/c/grp.c.p.yaml": proof("grp.c.p", "grp.c", "02-two"),
        "library/atoms/c/grp.d.p.yaml": proof("grp.d.p", "grp.d", "02-two", "lean:\n  path: x\n"),
        "library/atoms/c/grp.d.q.yaml": proof("grp.d.q", "grp.d", "03-three"),
        "library/atoms/c/grp.e.yaml": "id: grp.e\nkind: theorem\ncluster: c\nrequires:\n- atom: grp.b\n",
        "lean/lake-manifest.json": "{}",
        f"{w.NOTES}/plan.json": '{"skip": [], "asked": []}',
        f"{w.NOTES}/lane.md": "Begin `grp.b.p` with the kernel.\n",
        f"{w.NOTES}/other.md": "About grp.b.p.longer only.\n",
    }
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    git(root, "add", "-A")
    git(root, "commit", "-qm", "x")
    git(root, "remote", "add", "origin", str(remote))
    git(root, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")
    for key in ("user.name", "user.email"):
        git(root, "config", key, "t@t")
    monkeypatch.setattr(astra, "ROOT", root)
    monkeypatch.setattr(astra, "blobs", [])
    astra.blob.cache_clear()
    monkeypatch.setattr(w, "SETTLE", 0)
    monkeypatch.setattr(w, "packages", lambda: "ready")
    return root


@pytest.fixture
def github(monkeypatch):
    said, count = {}, [0]

    def gh(path, body=None, method=None):
        parts = path.split("?")[0].split("/")
        if parts[0] == "pulls" and body:
            return {"number": 77}
        if path.startswith("pulls?state=all&head="):
            branch = path.split(":", 1)[1].split("&")[0]
            return [p for p in said.get("pulls", []) if p["head"]["ref"] == branch]
        if parts[0] == "pulls":
            return said.get("pulls", [])
        if parts[:2] == ["issues", "comments"]:
            for some in said.values():
                for c in list(some):
                    if c["id"] == int(parts[2]):
                        if body is None and method is None:
                            return c.copy()
                        some.remove(c) if method == "DELETE" else c.update(body)
            return None
        some = said.setdefault(int(parts[1]), [])
        if len(parts) == 2:
            return {"comments": len(some)}
        if body is None:
            page = int(path.rsplit("=", 1)[1])
            return some[(page - 1) * 100:page * 100]
        count[0] += 1
        some.append({"id": count[0], "body": body["body"], "author_association": "OWNER", "user": {"login": "o"},
                     "html_url": f"https://x/{count[0]}"})
        return some[-1]
    monkeypatch.setattr(astra, "gh", gh)
    return said


def older(github, hours):
    """Let every claim be older than it is."""
    for c in github[w.BOARD]:
        claim = json.loads(w.CLAIM.search(c["body"])[1])
        claim["at"] = (datetime.datetime.fromisoformat(claim["at"]) - datetime.timedelta(hours=hours)).isoformat()
        c["body"] = w.written(claim, "x")


def certificate(root, name, atoms):
    folder = root / "build/work" / w.FOLDER / name
    folder.mkdir(parents=True)
    (folder / "One.lean").write_text("theorem one : True := trivial\n")
    (folder / "certificates.txt").write_text("".join(f"{a} | f | d | s\n" for a in atoms))


def test_a_piece_is_one_lesson_and_nobody_gets_it_twice(desk, github, capsys):
    w.main(["next", "certify"])
    said = capsys.readouterr().out
    assert "C1One" not in said and "COne1: certify" in said
    assert "grp.b.p\ngrp.a.p" in said  # another atom needs grp.b
    assert "lane.md" in said and "other.md" not in said
    w.main(["next", "certify"])
    assert "CTwo1: certify" in capsys.readouterr().out
    w.main(["next", "certify"])
    assert "CThree1: certify\n" in capsys.readouterr().out  # its statement is certain already
    w.main(["next", "certify"])
    assert "Nothing is left" in capsys.readouterr().out


def test_of_two_that_ask_at_once_the_earlier_gets_it(desk, github):
    first = {"name": "N1", "kind": "certify", "units": ["atom:a"], "state": "working", "at": w.now().isoformat()}
    second = {**first, "name": "N2"}
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(first, "x")})
    assert not w.take(second)
    assert [c["name"] for c in w.board()] == ["N1"]


def continue_board(monkeypatch):
    """Simulate a full issue without moving any of its comments."""
    earlier = w.BOARD
    monkeypatch.setattr(w, "BOARD", earlier + 10000)
    monkeypatch.setattr(w, "BOARDS", (*w.BOARDS, w.BOARD))
    return earlier


def test_board_continuation_keeps_the_old_claims_and_checks_them_for_conflicts(desk, github, monkeypatch):
    for _ in range(100):
        astra.gh(f"issues/{w.BOARD}/comments", {"body": "coordination note"})
    claim = {"name": "First", "kind": "certify", "units": ["atom:grp.a.p"], "sol_lane": "proofs",
             "state": "working", "at": w.now().isoformat()}
    assert w.take(claim.copy())
    old = continue_board(monkeypatch)
    assert not w.take({**claim, "name": "Duplicate"})
    assert not w.take({**claim, "name": "Second", "units": ["atom:grp.b.p"]})
    assert w.take({**claim, "name": "Second", "units": ["atom:grp.b.p"], "sol_lane": "atoms"})
    assert len(github[old]) == 101 and len(github[w.BOARD]) == 1
    first, second = w.board()
    assert first["sol_lane"] == "proofs"
    assert [first["name"], second["name"]] == ["First", "Second"]
    assert first["comment"] < second["comment"]


def test_board_continuation_preserves_a_handoff_and_its_next_round(desk, github, monkeypatch, tmp_path):
    w.main(["next", "certify"])
    original = w.board()[0]["comment"]
    old = continue_board(monkeypatch)
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: COne1\ngrp.a.p and grp.b.p need a correction.\n")
    w.main(["finish", "COne1", "--report", str(report)])
    first = w.board()[0]
    assert first["comment"] == original and first["place"] == w.BOARD
    assert len(github[old]) == 1 and len(github[w.BOARD]) == 1
    previous = continue_board(monkeypatch)
    report.write_text("## Opus 5.6 answer: COne1\nPlease check again.\n")
    w.main(["answer", "COne1", "--report", str(report)])
    answered = w.board()[0]
    assert answered["comment"] == original and answered["turn"] == w.ASTRA
    assert answered["place"] == w.BOARD and answered["said"] == github[w.BOARD][0]["html_url"]
    assert len(github[previous]) == 1
    w.main(["next", "certify"])
    first, second = w.board()
    assert second["round"] == 2 and second["after"] == original
    assert not w.holds(first, w.board()) and w.holds(second, w.board())
    certificate(desk, "COne1", ["grp.a.p", "grp.b.p"])
    run = w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report.write_text(f"## {astra.NAME} certificates: COne1\nBoth now covered.\n")
    w.main(["finish", "COne1", "--report", str(report)])
    assert w.board()[-1]["place"] == 77 and "Next: Opus 5.6" in github[77][0]["body"]


def test_a_piece_left_behind_goes_on_from_its_branch(desk, github, capsys):
    w.main(["next", "certify"])
    certificate(desk, "COne1", ["grp.a.p"])
    w.main(["save", "COne1"])
    old = w.desk("COne1").read_text()
    older(github, w.STALE + 1)
    capsys.readouterr()
    w.main(["next"])
    said = capsys.readouterr().out
    assert "COne1: certify" in said and "the work of an earlier session" in said
    assert (desk / "build/work" / w.FOLDER / "COne1/One.lean").exists()
    w.desk("COne1").write_text(old)  # the first session wakes up
    with pytest.raises(SystemExit, match="no longer yours"):
        w.main(["save", "COne1"])


def test_only_the_folder_of_the_piece_is_saved(desk, github):
    w.main(["next", "certify"])
    (desk / "build/work/library/atoms/c/grp.a.yaml").write_text("changed")
    with pytest.raises(SystemExit, match="grp.a.yaml"):
        w.main(["save", "COne1"])
    with pytest.raises(SystemExit, match="not saved"):
        w.main(["next", "certify"])


def test_what_is_left_needs_a_reason_and_is_not_given_out_again(desk, github, tmp_path, monkeypatch, capsys):
    w.main(["next", "certify"])
    certificate(desk, "COne1", ["grp.a.p"])
    ran, run = [], w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: ran.append(a) or "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: COne1\n")
    with pytest.raises(SystemExit, match="grp.b.p"):
        w.main(["finish", "COne1", "--report", str(report)])
    report.write_text(f"## {astra.NAME} certificates: COne1\ngrp.b.p: step 2 is false. @someone <!-- x -->\n")
    w.main(["finish", "COne1", "--report", str(report)])
    claim = w.board()[0]
    assert ran and claim["state"] == "done" and claim["left"] == ["grp.b.p"]
    assert git(desk, "log", "-1", "--format=%an %ae", "origin/codex/cert-c-one1") == f"{astra.NAME} noreply@openai.com"
    assert claim["turn"] == w.OPUS and claim["place"] == 77 and "Next: Opus 5.6" in github[77][0]["body"]
    older(github, 1000)
    capsys.readouterr()
    w.main(["next", "certify"])
    assert "CTwo1" in capsys.readouterr().out
    w.main(["back", "COne1"])
    w.main(["next", "certify"])
    assert "COne2: certify" in capsys.readouterr().out
    assert not (w.work() / w.FOLDER / "COne1").exists()


def test_a_certificate_comes_back_with_the_corrected_text(desk, github, tmp_path, monkeypatch, capsys):
    w.main(["next", "certify"])
    certificate(desk, "COne1", ["grp.a.p", "grp.b.p"])
    run = w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: COne1\n")
    w.main(["finish", "COne1", "--report", str(report)])
    (desk / "library/atoms/c/new.yaml").write_text("corrected\n")
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "corrected")
    git(desk, "push", "-q", "origin", f"HEAD:{w.board()[0]['start']}")
    report.write_text("## Opus 5.6 answer: COne1\nThe statement has changed.\n")
    w.main(["answer", "COne1", "--sha", "HEAD", "--report", str(report)])
    real = astra.gh
    branch = w.branch_of("COne1")
    pr = dict(state="open", head=dict(ref=branch, sha=git(desk, "rev-parse", f"origin/{branch}")),
              base=dict(ref=w.board()[0]["start"]))
    monkeypatch.setattr(astra, "gh", lambda path, *a, **kw: pr if path == "pulls/77" else real(path, *a, **kw))
    capsys.readouterr()
    w.main(["next", "certify"])
    said = capsys.readouterr().out
    assert "COne1: certify" in said and "Round 2" in said and "grp.a.p" in said
    assert (desk / "build/work/library/atoms/c/new.yaml").exists()
    assert (desk / "build/work" / w.FOLDER / "COne1/One.lean").exists()


def test_a_review_is_recorded_and_kinds_take_turns(desk, github, tmp_path, capsys):
    w.main(["next"])
    w.main(["next"])
    said = capsys.readouterr().out
    assert "COne1: certify" in said and "ReadDevA1: review" in said and "drills:dev.a" in said
    report = tmp_path / "review.md"
    report.write_text(f"## {astra.NAME} review of dev.a\nSound.\n")
    w.main(["post", "ReadDevA1", "--report", str(report)])
    assert not astra.queue(*astra.present("origin/main", astra.AHEAD), *astra.records())
    assert w.to_review(w.Library(), w.board(), astra.ledger()) is None


def test_open_claims_of_a_pull_request_come_first(desk, github, tmp_path, monkeypatch, capsys):
    page = "library/pages/grp.x.mathematics.yaml"
    (desk / page).parent.mkdir()
    (desk / page).with_name("grp.w.mathematics.yaml").write_text("- id: old\n  lean:\n    status: open\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "an open claim that the pull request only inherits")
    git(desk, "push", "-q", "origin", "HEAD:main", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")
    git(desk, "checkout", "-q", "-b", "claude/page")
    (desk / page).write_text("- id: one\n  lean:\n    status: open\n- id: two\n  lean:\n    status: certified\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "page")
    git(desk, "push", "-q", "origin", "claude/page")
    # another claim there has been certified in the base branch since
    (desk / page).with_name("grp.v.mathematics.yaml").write_text("- id: v\n  lean:\n    status: open\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "copied")
    git(desk, "push", "-q", "origin", "HEAD:claude/page")
    git(desk, "checkout", "-q", "main")
    (desk / page).with_name("grp.v.mathematics.yaml").write_text("- id: v\n  lean:\n    status: certified\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "certified")
    git(desk, "push", "-q", "origin", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")
    pull = {"number": 7, "draft": False, "head": {"ref": "claude/page", "repo": {"full_name": astra.REPO}}, "base": {"ref": "main"}}
    github["pulls"] = [pull, {**pull, "number": 8, "draft": True}]
    w.main(["next", "certify"])
    said = capsys.readouterr().out
    assert "ClaimsGrpX1: certify" in said and f"Certify every entry of {page}" in said and "at claude/page" in said
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: ClaimsGrpX1\n")
    with pytest.raises(SystemExit, match="grp.x.mathematics.yaml#one$"):
        w.main(["finish", "ClaimsGrpX1", "--report", str(report)])


def test_a_piece_goes_back_and_forth_until_it_is_settled(desk, github, tmp_path, capsys):
    def write(name, text):
        (tmp_path / name).write_text(text)
        return str(tmp_path / name)
    w.main(["next", "review"])
    w.main(["post", "ReadDevA1", "--report", write("a", f"## {astra.NAME} review of dev.a\nLine 1 is false. @someone\n")])
    (desk / "library/developments/dev.a.md").write_text("A reading on its way.\n")
    git(desk, "commit", "-qam", "on its way")
    git(desk, "push", "-q", "origin", "HEAD:main")
    capsys.readouterr()
    w.main(["next", "review"])  # nobody else gets it before the answer, even if its text changes
    assert "reading:dev.a" not in capsys.readouterr().out
    with pytest.raises(SystemExit, match="must begin"):
        w.main(["answer", "ReadDevA1", "--report", write("b", "Fixed.")])
    (desk / "library/developments/dev.a.md").write_text("A better reading.\n")
    git(desk, "commit", "-qam", "better")
    git(desk, "push", "-q", "origin", "HEAD:claude/fix")
    w.main(["answer", "ReadDevA1", "--sha", "origin/claude/fix", "--report", write("b", "## Opus 5.6 answer\nFixed.")])
    with pytest.raises(SystemExit, match="does not wait"):
        w.main(["answer", "ReadDevA1", "--report", write("b", "## Opus 5.6 answer\nAgain.")])
    capsys.readouterr()
    w.main(["next", "review"])
    said = capsys.readouterr().out
    assert "ReadDevA1: review" in said and "Round 2" in said and git(desk, "rev-parse", "HEAD") in said
    w.main(["post", "ReadDevA1", "--settled", "--report", write("c", f"## {astra.NAME} review of dev.a\nRight now.\n")])
    heads = [c["body"].splitlines()[0] for c in github[astra.LEDGER] if "round" in c["body"].splitlines()[0]]
    assert [h for h in heads if h.startswith("**")] == [
        "**ReadDevA1, round 1. Next: Opus 5.6.**", "**ReadDevA1, round 1. Next: GPT-6.3 Astra.**", "**ReadDevA1, round 2. Settled.**"]
    assert not any("@someone" in c["body"] for c in github[astra.LEDGER])
    git(desk, "push", "-q", "origin", "HEAD:main", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")  # the corrected text counts as read
    w.main(["next", "review"])
    assert "Nothing is left" in capsys.readouterr().out


def test_a_merged_text_that_a_pull_request_changes_is_read_only_there(desk, github):
    git(desk, "checkout", "-q", "-b", "claude/new", "origin/main")
    (desk / "library/developments/dev.a.md").write_text("A corrected reading.\n")
    git(desk, "commit", "-qam", "new")
    git(desk, "push", "-q", "origin", "claude/new")
    git(desk, "fetch", "-q", "origin")
    github["pulls"] = [{"number": 7, "id": 0, "draft": False, "base": {"ref": "main"},
                        "head": {"ref": "claude/new", "repo": {"full_name": astra.REPO}}}]
    library = w.Library()
    tree = library.pulls[0][2]
    read = [{"unit": "reading:dev.a", "text": tree.fingerprint("reading:dev.a")}]
    assert w.to_review(library, [], ([], set(), []))["shas"]["reading:dev.a"] == tree.sha
    assert w.to_review(library, [], (read, set(), []))["units"] == ["drills:dev.a"]


def test_what_the_plan_puts_first_is_read_first(desk, github, capsys):
    (desk / "library/pages").mkdir()
    (desk / "library/pages/grp.z.md").write_text("A page.\n")
    (desk / w.NOTES / "plan.json").write_text('{"skip": [], "asked": [], "first": ["page:grp.none", "page:grp.z"]}')
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "first")
    git(desk, "push", "-q", "origin", "HEAD:main")
    w.main(["next"])
    assert "page:grp.z" in capsys.readouterr().out
    w.main(["next"])
    assert "page:grp.z" not in capsys.readouterr().out



def test_what_the_plan_puts_first_comes_before_what_a_session_left_behind(desk, github, capsys):
    (desk / "library/pages").mkdir()
    (desk / "library/pages/grp.z.md").write_text("A page.\n")
    (desk / w.NOTES / "plan.json").write_text('{"skip": [], "asked": [], "first": ["page:grp.z"]}')
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "first")
    git(desk, "push", "-q", "origin", "HEAD:main")
    w.main(["next", "certify"])
    certificate(desk, "COne1", ["grp.a.p"])
    w.main(["save", "COne1"])
    older(github, w.STALE + 1)
    capsys.readouterr()
    w.main(["next"])
    assert "page:grp.z" in capsys.readouterr().out
    w.main(["next"])
    assert "COne1: certify" in capsys.readouterr().out


def test_a_proof_with_a_settled_certificate_is_still_read(desk, github):
    library = w.Library()
    records = ([], {"atom:grp.a.p"}, [])
    piece = {"name": "COne1", "kind": "certify", "units": ["atom:grp.a.p"], "state": "done", "comment": 1,
             "at": w.now().isoformat()}
    assert w.to_review(library, [{**piece, "turn": w.OPUS}], records, ["atom:grp.a.p"]) is None
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written({**piece, "turn": w.CLOSED}, "settled")})
    review = w.to_review(library, w.board(), records, ["atom:grp.a.p"])
    assert review["units"] == ["atom:grp.a.p"]
    assert w.take({**review, "state": "working", "at": w.now().isoformat()})
    assert [c["name"] for c in w.board()] == ["COne1", review["name"]]


@pytest.mark.parametrize("kind, name, accepted", [
    ("review", "Read1", True),
    ("review", "COne1", False),
    ("certify", "CTwo1", False),
])
def test_closed_certificate_releases_only_review_work(desk, github, kind, name, accepted):
    piece = {"name": "COne1", "kind": "certify", "units": ["atom:grp.a.p"], "state": "done",
             "turn": w.CLOSED, "at": w.now().isoformat()}
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(piece, "settled")})
    claim = {"name": name, "kind": kind, "units": ["atom:grp.a", "atom:grp.a.p"],
             "state": "working", "at": w.now().isoformat()}
    assert w.take(claim) is accepted
    expected = ["COne1", name] if accepted else ["COne1"]
    assert [c["name"] for c in w.board()] == expected


@pytest.mark.parametrize("kind, state, turn", [
    ("certify", "working", None),
    ("certify", "done", w.OPUS),
    ("certify", "done", w.ASTRA),
    ("review", "working", None),
])
def test_new_conflict_on_any_unit_still_blocks_a_review(desk, github, kind, state, turn):
    prior = {"name": "First", "kind": kind, "units": ["atom:grp.b.p"], "at": w.now().isoformat(),
             "state": state, "turn": turn}
    astra.gh(f"issues/{w.BOARD}/comments", {"body": w.written(prior, "first")})
    review = {"name": "Second", "kind": "review", "units": ["atom:grp.a.p", "atom:grp.b.p"],
              "state": "working", "at": w.now().isoformat()}
    assert not w.take(review)
    assert [c["name"] for c in w.board()] == ["First"]


def test_the_plan_can_put_a_whole_pull_request_first(desk, github):
    for number, name in ((7, "one"), (8, "two")):
        git(desk, "checkout", "-q", "-b", f"claude/{name}", "origin/main")
        (desk / f"library/developments/dev.{name}.md").write_text("A new reading.\n")
        (desk / f"library/atoms/c/grp.{name}.yaml").write_text(f"id: grp.{name}\nkind: theorem\ncluster: c\nbody: New.\n")
        git(desk, "add", "library")
        git(desk, "commit", "-qm", name)
        git(desk, "push", "-q", "origin", f"claude/{name}")
        github.setdefault("pulls", []).append(pull(number, f"claude/{name}", "main"))
    git(desk, "fetch", "-q", "origin")
    library, records, seen = w.Library(), ([], set(), []), set()
    while piece := w.to_review(library, [], records, ["pull:8"], seen):
        assert piece["place"] == 8
        seen |= set(piece["units"])
    assert seen == {"reading:dev.two", "atom:grp.two"}
    assert w.to_review(library, [], records, ["pull:12345"]) is None


def test_a_claim_written_on_one_line_counts():
    short = "- id: one\n  lean: {status: open, scope: To be written.}\n- id: two\n  lean: {status: certified, path: x}\n"
    assert w.entries(short, "open") == ["one"]
    assert w.entries(short, "certified") == ["two"]
    filled = lean_accept.enter(short, "one", "lean/A.lean", "A.t", "all")
    assert w.entries(filled, "certified") == ["one", "two"]
    assert yaml.safe_load(filled)[0]["lean"]["declaration"] == "A.t"


def test_a_reading_that_is_put_first_brings_its_drills(desk, github):
    assert w.to_review(w.Library(), [], ([], set(), []), ["reading:dev.a"])["units"] == ["reading:dev.a", "drills:dev.a"]


def test_the_pull_requests_that_the_plan_wants_soon_come_first(desk, github):
    for number, name in ((7, "one"), (8, "two")):
        git(desk, "checkout", "-q", "-b", f"claude/{name}", "origin/main")
        (desk / f"library/developments/dev.{name}.md").write_text("A new reading.\n")
        git(desk, "add", "library")
        git(desk, "commit", "-qm", name)
        git(desk, "push", "-q", "origin", f"claude/{name}")
        github.setdefault("pulls", []).append({"number": number, "id": 0, "draft": False, "base": {"ref": "main"},
                                           "head": {"ref": f"claude/{name}", "repo": {"full_name": astra.REPO}}})
    git(desk, "fetch", "-q", "origin")
    assert w.to_review(w.Library(), [], ([], set(), []))["units"] == ["reading:dev.one"]
    assert w.to_review(w.Library(soon=[9, 8]), [], ([], set(), []))["units"] == ["reading:dev.two"]
    github["pulls"][1]["labels"] = [{"name": w.SOON}]
    assert w.to_review(w.Library(), [], ([], set(), []))["units"] == ["reading:dev.two"]
    assert w.to_review(w.Library(soon=[7]), [], ([], set(), []))["units"] == ["reading:dev.one"]


def test_what_the_owner_judges_never_reaches_astra(desk, github):
    page = desk / "library/pages/phil.x.mathematics.yaml"
    page.parent.mkdir()
    page.write_text("- id: one\n  lean:\n    status: open\n")
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "claims")
    git(desk, "push", "-q", "origin", "HEAD:main", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")

    def certify(library):
        return {unit for _, _, _, unit, *_ in w.uncertified(library, set(), {})}
    assert {"file:library/pages/phil.x.mathematics.yaml", "atom:grp.a.p"} <= certify(w.Library())
    assert not {"file:library/pages/phil.x.mathematics.yaml", "atom:grp.a.p"} & certify(w.Library(kept=["phil.", "grp.a."]))
    assert w.to_review(w.Library(), [], ([], set(), []))["units"][0] == "reading:dev.a"
    assert w.to_review(w.Library(kept=["dev.a"]), [], ([], set(), [])) is None


def test_a_reading_waits_for_its_three_passes(desk, github, monkeypatch):
    held = {"passes": ["reading:dev.", "drills:dev."]}
    nothing = ([], set(), [])
    answered = {"name": "ReadDevA1", "kind": "review", "units": ["reading:dev.a"], "state": "done", "turn": w.ASTRA,
                "comment": 8, "at": w.now().isoformat()}
    todo = {"asked": []}

    def record(*passes):
        path = desk / "library/quality/dev.a.yaml"
        path.parent.mkdir(exist_ok=True)
        path.write_text("text: dev.a\npasses:\n" + "".join(f"- pass: {p}\n" for p in passes))
        git(desk, "add", "library")
        git(desk, "commit", "-qm", "record")
        git(desk, "push", "-q", "origin", "HEAD:main", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")
        astra.git("fetch", "-q", "origin")
        return w.Library(**held)

    assert set(w.review_queue(w.Library(), [], nothing)) == {"reading:dev.a", "drills:dev.a"}
    assert not w.review_queue(w.Library(**held), [], nothing)
    for passes in (["draft", "lift"], ["draft", "spark", "lift"], ["draft", "spark"]):
        library = record(*passes)
        assert not w.review_queue(library, [], nothing)
        assert w.choose("review", [answered], library, todo, nothing) is None
    library = record("lift", "spark", "check")
    assert set(w.review_queue(library, [], nothing)) == {"reading:dev.a", "drills:dev.a"}
    assert w.choose("review", [answered], library, todo, nothing)["round"] == 2


def test_a_claim_added_to_a_finished_file_is_new_work(desk, github, tmp_path, monkeypatch, capsys):
    page = desk / "library/pages/grp.x.mathematics.yaml"
    page.parent.mkdir()

    def write(*ids):
        page.write_text("".join(f"- id: {i}\n  lean:\n    status: open\n" for i in ids))
        git(desk, "add", "library")
        git(desk, "commit", "-qm", "claims")
        git(desk, "push", "-q", "origin", "HEAD:main", f"HEAD:{astra.AHEAD.removeprefix('origin/')}")
    write("one", "two")
    run = w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report = tmp_path / "report.md"
    name = str(page.relative_to(desk))
    w.main(["next", "certify"])
    assert f"every entry of {name}" in capsys.readouterr().out
    certificate(desk, "ClaimsGrpX1", [f"{name}#one"])
    report.write_text(f"## {astra.NAME} certificates: ClaimsGrpX1\ntwo is hard.\n")
    w.main(["finish", "ClaimsGrpX1", "--report", str(report)])
    report.write_text("## Opus 5.6 answer: ClaimsGrpX1\nThanks.\n")
    w.main(["answer", "ClaimsGrpX1", "--close", "--report", str(report)])
    claims, library = w.board(), w.Library()
    assert not w.to_certify(library, claims)["units"][0].startswith("file:")  # nothing new in it
    write("one", "two", "three")
    capsys.readouterr()
    w.main(["next", "certify"])
    said = capsys.readouterr().out
    assert "ClaimsGrpX2: certify" in said and f"these entries of {name}: three" in said
    with pytest.raises(SystemExit, match="grp.x.mathematics.yaml#three$"):
        report.write_text(f"## {astra.NAME} certificates: ClaimsGrpX2\n")
        w.main(["finish", "ClaimsGrpX2", "--report", str(report)])


def test_a_claim_that_a_pull_request_adds_to_a_certified_file_is_new_work(desk, github, capsys):
    name = "library/pages/grp.x.mathematics.yaml"
    page = desk / name
    page.parent.mkdir()

    def write(branch, **statuses):
        page.write_text("".join(f"- id: {i}\n  lean:\n    status: {s}\n" for i, s in statuses.items()))
        git(desk, "add", "library")
        git(desk, "commit", "-qm", "claims")
        git(desk, "push", "-q", "origin", *(f"HEAD:{b}" for b in branch))
    write(["main", astra.AHEAD.removeprefix("origin/")], one="certified", two="certified")
    write(["claude/page"], one="certified", two="open", three="open")  # two was certified in the base branch since
    github["pulls"] = [{"number": 7, "draft": False, "head": {"ref": "claude/page", "repo": {"full_name": astra.REPO}},
                        "base": {"ref": "main"}}]
    w.main(["next", "certify"])
    said = capsys.readouterr().out
    assert "ClaimsGrpX1: certify" in said and f"these entries of {name}: three.\n" in said


def test_a_session_that_may_not_push_gets_reviews_only(desk, github, monkeypatch, capsys):
    monkeypatch.setattr(w, "may_push", lambda: "remote: Permission denied")
    assert w.main(["next", "certify"]) == 1
    assert not github.get(w.BOARD)
    w.main(["next"])
    said = capsys.readouterr().out
    assert "Permission denied" in said and "ReadDevA1: review" in said


def test_the_push_is_tried_without_pushing(desk, monkeypatch):
    monkeypatch.setattr(astra, "PAUSES", ())
    assert w.may_push() == ""
    assert "cert-try" not in git(desk, "ls-remote", "origin")
    git(desk, "remote", "set-url", "origin", "/nowhere")
    assert "nowhere" in w.may_push()


def test_a_change_that_leaves_the_mathematics_alone_is_not_read_again(desk, github, capsys):
    """The owner: Astra reviews a change if and only if the mathematics changed."""
    ahead = astra.AHEAD.removeprefix("origin/")

    def reading(name, front, body, *branches):
        path = desk / f"library/developments/{name}.md"
        path.write_text(f"---\nid: {name}\n{front}---\n{body}\n")
        git(desk, "add", "library")
        git(desk, "commit", "-qm", name)
        git(desk, "push", "-q", "origin", *(f"HEAD:{b}" for b in branches))
    same = "mathematics-changed: no\n"
    for name in ("dev.read", "dev.new"):
        reading(name, "", "Text.", "main", ahead)
    astra.comment(astra.LEDGER, "read", *(astra.record(u, astra.Tree("HEAD")) for u in ("reading:dev.read", "reading:dev.a", "drills:dev.a")))
    git(desk, "checkout", "-q", "-b", "claude/raise")
    for name in ("dev.read", "dev.new"):
        reading(name, same, "Text with a tool.", "claude/raise")
    reading("dev.false", "mathematics-changed: yes\n", "New.", "claude/raise")
    github["pulls"] = [{"id": 0, "number": 7, "draft": False, "head": {"ref": "claude/raise", "repo": {"full_name": astra.REPO}}, "base": {"ref": ahead}}]

    def gets():
        w.main(["next", "review"])
        return capsys.readouterr().out
    assert "reading:dev.false" in gets()  # the only one in the pull request whose mathematics is new
    w.main(["board"])
    assert "#7: 1 texts to read, 1 with the mathematics of a text not read yet, 1 pieces not settled" in capsys.readouterr().out
    said = gets()
    assert "reading:dev.new" in said and git(desk, "rev-parse", "claude/raise") in said  # never read: after the others, as it stands now
    assert "Nothing is left" in gets()
    report = desk / "build/report.md"
    report.write_text(f"## {astra.NAME} review\nNothing to correct.\n")
    for name in ("ReadDevNew1", "ReadDevFalse1"):
        w.main(["post", name, "--report", str(report), "--settled"])
    w.main(["board"])
    assert "#7: nothing left" in capsys.readouterr().out
    # once merged, the text that was read before counts as read, for the desk too
    git(desk, "push", "-q", "origin", f"HEAD:{ahead}")
    github["pulls"] = []
    assert ("reading:dev.read", astra.Tree("HEAD").fingerprint("reading:dev.read")) in {(r["unit"], r["text"]) for r in astra.records()[0]}
    # the line speaks of that change, not of the next one
    git(desk, "checkout", "-q", "-b", "claude/later")
    reading("dev.read", same, "Another theorem.", "claude/later")
    github["pulls"] = [{"number": 8, "draft": False, "head": {"ref": "claude/later", "repo": {"full_name": astra.REPO}}, "base": {"ref": ahead}}]
    assert "reading:dev.read" in gets()


def test_a_certificate_adds_no_mathematics(desk):
    name = "library/drills/dev.a.yaml"
    trees = []
    for text in ("- id: one\n  answer: 2\n  lean:\n    status: open\n", "- id: one\n  answer: 2\n  lean:\n    status: certified\n    path: x\n",
                 "- id: one\n  answer: 3\n  lean:\n    status: certified\n    path: x\n", "- id: one\n  answer: 3\n- id: two\n"):
        (desk / name).write_text(text)
        git(desk, "commit", "-qam", "x")
        trees.append(astra.Tree("HEAD"))
    opened, certified, changed, more = trees
    assert astra.only_certificates(opened, certified, "drills:dev.a")
    assert not astra.only_certificates(certified, changed, "drills:dev.a")
    assert astra.new_claims(changed, more, "drills:dev.a") == ["two"]
    assert astra.new_claims(certified, opened, "drills:dev.a") == ["one"]
    # an entry that was read is found again behind its certificate, whatever pull request brought it
    read = [json.loads(astra.RECORD.search(astra.record("drills:dev.a", opened))[1])]
    assert [u for u, _, _ in astra.unchanged(certified, "HEAD~3", ["drills:dev.a"], read, [])] == ["drills:dev.a"]
    assert not astra.unchanged(changed, "HEAD~3", ["drills:dev.a"], read, [])


def test_other_texts_are_declared_by_hand(desk, github, monkeypatch, capsys):
    base = git(desk, "rev-parse", "HEAD")
    (desk / "library/pages").mkdir()
    (desk / "library/pages/grp.new.md").write_text("New.\n")
    (desk / "library/developments/dev.a.md").write_text("A reading, better set.\n")
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "x")
    pull = {"head": {"sha": git(desk, "rev-parse", "HEAD"), "repo": {"full_name": astra.REPO}}, "base": {"sha": base}}
    git(desk, "push", "-q", "origin", "HEAD:claude/words")
    real = astra.gh
    monkeypatch.setattr(astra, "gh", lambda path, *more: pull if path == "pulls/7" else real(path, *more))
    with pytest.raises(SystemExit):  # it asks for a reason
        astra.main(["same", "--pr", "7", "reading:dev.a"])
    with pytest.raises(SystemExit, match="is new"):
        astra.main(["same", "--pr", "7", "page:grp.new", "--why", "words"])
    astra.main(["same", "--pr", "7", "reading:dev.a", "--why", "words only --> compared by Opus 5.6"])
    (one,) = astra.ledger()[2]
    assert one["unit"] == "reading:dev.a" and one["was"] == astra.Tree(base).fingerprint("reading:dev.a") and "-->" in one["why"]


def test_the_queue_reads_every_page_of_open_pull_requests(monkeypatch):
    """GitHub gives a hundred at a time, and the newest come last."""
    pulls = [{"number": n} for n in range(1, 107)]

    def gh(path, *args, **kwargs):
        page = int(path.rsplit("&page=", 1)[1])
        return pulls[100 * (page - 1):100 * page]

    monkeypatch.setattr(w.astra, "gh", gh)
    assert [p["number"] for p in w.pulls_open()] == list(range(1, 107))


def test_the_claims_of_a_pull_request_can_let_the_others_go_first(desk, github):
    pulls = []
    for number, name in ((7, "one"), (8, "two")):
        git(desk, "checkout", "-q", "-b", f"claude/{name}", "origin/main")
        path = desk / f"library/inquiries/{name}/mathematics.yaml"
        path.parent.mkdir(parents=True)
        path.write_text("- id: a\n  lean:\n    status: open\n")
        git(desk, "add", "library")
        git(desk, "commit", "-qm", name)
        git(desk, "push", "-q", "origin", f"claude/{name}")
        pulls.append({"number": number, "id": 0, "draft": False, "base": {"ref": "main"},
                      "head": {"ref": f"claude/{name}", "repo": {"full_name": astra.REPO}}})
    github["pulls"] = pulls
    git(desk, "fetch", "-q", "origin")
    assert w.to_certify(w.Library(), [])["start"] == "claude/one"
    assert w.to_certify(w.Library(last=[7]), [])["start"] == "claude/two"
    first = {**w.to_certify(w.Library(last=[7]), []), "comment": 1, "state": "working", "at": w.now().isoformat()}
    assert w.to_certify(w.Library(last=[7]), [first])["start"] == "claude/one"  # still before what is merged


def pull(number, branch, base=astra.AHEAD.removeprefix("origin/")):
    return {"id": -number, "number": number, "draft": False, "head": {"ref": branch, "repo": {"full_name": astra.REPO}}, "base": {"ref": base}}


def test_the_writer_hears_of_certificates_on_their_own_pull_request(desk, github, tmp_path, monkeypatch, capsys):
    git(desk, "checkout", "-q", "-b", "claude/new")
    (desk / "library/atoms/c/grp.n.p.yaml").write_text(proof("grp.n.p", "grp.n", "09-new"))
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "new")
    git(desk, "push", "-q", "origin", "claude/new")
    git(desk, "checkout", "-q", "main")
    github["pulls"] = [pull(7, "claude/new")]
    w.main(["next", "certify"])
    name = w.board()[0]["name"]
    certificate(desk, name, ["grp.n.p"])
    run = w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: {name}\n")
    w.main(["finish", name, "--report", str(report)])
    assert len(github[7]) == 1 and "1 certificates" in github[7][0]["body"] and "#77" in github[7][0]["body"]
    capsys.readouterr()
    w.main(["board"])
    assert f"for #7        {name}" in capsys.readouterr().out


def test_a_review_goes_to_a_pull_request_that_is_open_and_changes_the_text(desk, github, tmp_path):
    ahead = astra.AHEAD.removeprefix("origin/")
    (desk / "library/developments/dev.a.md").write_text("A reading ahead.\n")
    git(desk, "commit", "-qam", "ahead")
    git(desk, "push", "-q", "origin", f"HEAD:{ahead}", "HEAD:claude/same")
    github["pulls"] = [pull(5, "claude/same", "main")]
    claim = w.to_review(w.Library(), w.board(), astra.ledger())
    assert claim["place"] == 5
    github["pulls"] = [pull(6, "claude/same")]  # the same commit, but it changes nothing there
    w.main(["next", "review"])
    assert w.board()[0]["place"] == astra.LEDGER
    # given out for 5, which has been merged since; 8 changes the text now
    claim = {**claim, "said": ""}
    git(desk, "checkout", "-q", "-b", "claude/later")
    (desk / "library/developments/dev.a.md").write_text("A later reading.\n")
    git(desk, "commit", "-qam", "later")
    git(desk, "push", "-q", "origin", "claude/later")
    github["pulls"] = [pull(8, "claude/later")]
    assert w.writers(claim) == 8
    github["pulls"] = []
    assert w.writers(claim) is None


def test_a_lane_belongs_to_the_session_that_names_it(desk, github, tmp_path, capsys):
    for name in ("b", "c"):
        (desk / f"library/developments/dev.{name}.md").write_text("A reading.\n")
    (desk / w.NOTES / "plan.json").write_text(json.dumps(
        {"skip": [], "asked": [], "first": ["reading:dev.a"], "lanes": {"study": ["reading:dev.b", "reading:dev.a"]}}))
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "lanes")
    git(desk, "push", "-q", "origin", "HEAD:main")
    report, reply = tmp_path / "r.md", tmp_path / "a.md"
    report.write_text(f"## {astra.NAME} review\n")
    reply.write_text("## Opus 5.6 answer\n")

    def next_units(*args):
        capsys.readouterr()
        w.main(["next", *args])
        said = capsys.readouterr().out
        return [u for u in ("reading:dev.a", "drills:dev.a", "reading:dev.b", "reading:dev.c") if f"{u}\n" in said]

    assert next_units("review") == ["reading:dev.c"]
    assert next_units("review") == []  # what is left is kept for the lane, also the drills and what the plan puts first
    assert next_units("--lane", "study") == ["reading:dev.b"]
    name = next(c["name"] for c in w.board() if c["units"] == ["reading:dev.b"])
    w.main(["post", name, "--report", str(report)])
    w.main(["answer", name, "--report", str(reply)])
    assert next_units("review") == []
    assert next_units("--lane", "study") == ["reading:dev.b"]  # the answer to its report, before new work
    w.main(["post", name, "--report", str(report)])
    w.main(["answer", name, "--report", str(reply)])
    assert next_units("--lane", "study") == ["reading:dev.b"]
    w.main(["post", name, "--report", str(report), "--settled"])
    assert next_units("--lane", "study") == ["reading:dev.a", "drills:dev.a"]
    assert next_units("--lane", "study") == []
    with pytest.raises(SystemExit, match="no lane other"):
        w.main(["next", "--lane", "other"])


def test_an_answer_that_its_lane_leaves_lying_goes_to_any_session(desk, github):
    claim = {"name": "N1", "kind": "review", "units": ["reading:dev.a"], "state": "done", "turn": w.ASTRA, "lane": "study",
             "at": w.now().isoformat(), "comment": 1}
    todo = {"asked": [], "lanes": {"study": ["reading:dev.a"]}}
    library, records = w.Library(), ([], set(), [])
    assert w.choose("review", [claim], library, todo, records) is None
    claim["at"] = (w.now() - datetime.timedelta(hours=w.STALE + 1)).isoformat()
    assert w.choose("review", [claim], library, todo, records)["name"] == "N1"


def test_kinds_that_are_certified_here_stay_out_merged_or_not(desk, github):
    git(desk, "checkout", "-q", "-b", "claude/one", "origin/main")
    (desk / "library/atoms/c/grp.n.s.yaml").write_text(proof("grp.n.s", "grp.n", "04-four").replace("kind: proof", "kind: solution"))
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "one")
    git(desk, "push", "-q", "origin", "claude/one")
    git(desk, "checkout", "-q", "main")
    (desk / "library/atoms/c/grp.a.s.yaml").write_text(proof("grp.a.s", "grp.a", "01-one").replace("kind: proof", "kind: solution"))
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "merged")
    git(desk, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")
    github["pulls"] = [{"number": 7, "id": 0, "draft": False, "base": {"ref": "main"},
                        "head": {"ref": "claude/one", "repo": {"full_name": astra.REPO}}}]

    def units(everything=False, **more):
        return {unit for _, _, _, unit, *_ in w.uncertified(w.Library(**more), set(), {}, everything)}

    assert units() - units(here=["solution"]) == {"atom:grp.a.s", "atom:grp.n.s"}
    assert "atom:grp.a.p" in units(here=["solution"])
    assert units(everything=True, here=["solution"]) == units()


def test_proofs_that_the_plan_leaves_to_sessions_here_stay_out(desk, github):
    def units(everything=False, **more):
        return {unit for _, _, _, unit, *_ in w.uncertified(w.Library(**more), set(), {}, everything)}

    assert "atom:grp.a.p" in units()
    assert units() - units(ours=["grp.a.p"]) == {"atom:grp.a.p"}
    assert units(everything=True, ours=["grp.a.p"]) == units()


def test_claims_that_are_certified_here_stay_out(desk, github):
    (desk / "library/pages").mkdir()
    (desk / "library/pages/grp.z.mathematics.yaml").write_text("- id: one\n  lean:\n    status: open\n")
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "claims")
    git(desk, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")

    def files(**more):
        return [t[3] for t in w.uncertified(w.Library(**more), set(), {}) if t[3].startswith("file:")]

    assert files() == ["file:library/pages/grp.z.mathematics.yaml"]
    assert files(here=["claims"]) == []


def test_a_certificate_that_is_enough_spares_the_review(desk, github):
    text = proof("grp.a.p", "grp.a", "01-one")
    for name, folder in (("grp.a.p", "Sol/L1"), ("grp.b.p", "Index")):
        lean = f"lean:\n  path: lean/Arche/Lessons/{folder}/One.lean\n  declaration: x\n"
        (desk / f"library/atoms/c/{name}.yaml").write_text(text.replace("grp.a.p", name) + lean)
    git(desk, "add", "library")
    git(desk, "commit", "-qm", "certified")
    git(desk, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")
    both, records = ["atom:grp.a.p", "atom:grp.b.p"], ([], {"atom:grp.a.p", "atom:grp.b.p"}, [])
    assert w.to_review(w.Library(), [], records, both)["units"] == both
    assert w.to_review(w.Library(enough=["lean/Arche/Lessons/Sol/"]), [], records, both)["units"] == ["atom:grp.b.p"]


def test_desk_plan_reserves_276_distinct_titles_and_their_drills():
    plan = json.loads((Path(__file__).parents[1] / w.NOTES / "plan.json").read_text())
    titles = plan["lanes"]["desk-276"]
    assert len(set(titles)) == len(titles) == 276
    assert {k: sum(u.startswith(k + ":") for u in titles) for k in astra.KINDS if any(
        u.startswith(k + ":") for u in titles)} == {
            "atlas": 1, "arc": 2, "subject": 1, "treatise": 2, "inquiry": 60, "reading": 173, "page": 37}
    for lane, others in plan["lanes"].items():
        if lane != "desk-276":
            assert set(w.with_drills(others)).isdisjoint(w.with_drills(titles))
    assert len(plan["inquiry_sources"]) == 34
    assert all(k.startswith("inquiry:") and k in titles for k in plan["inquiry_sources"])


def test_desk_lane_keeps_a_previous_course_reply_and_skips_proof_work(desk, github):
    plan = {"first": ["reading:dev.a"], "asked": [], "lanes": {"courses": [], "desk-276": ["reading:dev.a"]}}
    done = dict(kind="review", state="done", name="ReadPast1", units=["reading:dev.a"], lane="courses",
                at=w.now().isoformat(), comment=8, turn=w.ASTRA)
    lib, records = w.Library(), ([], set(), [])
    assert w.choose("review", [done], lib, plan, records, "courses")["name"] == "ReadPast1"
    assert w.choose("review", [done], lib, plan, records, "desk-276") is None
    assert w.choose("review", [], lib, plan, records) is None
    first = w.choose("review", [], lib, plan, records, "desk-276")
    assert first["kind"] == "review" and first["units"] == ["reading:dev.a", "drills:dev.a"]
    first.update(comment=9, at=w.now().isoformat(), state="working")
    assert w.choose("review", [first], lib, plan, records, "desk-276") is None


def test_desk_split_inquiry_records_both_sources_and_rechecks_after_answer(desk, github, tmp_path, capsys):
    unit, assignment, chapter = "inquiry:one", "library/inquiries/one.yaml", "library/inquiries/one/text.md"
    plan = {"skip": [], "asked": [], "lanes": {"desk-276": [unit]}, "inquiry_sources": {unit: [30, 20]}}
    (desk / w.NOTES / "plan.json").write_text(json.dumps(plan))
    git(desk, "commit", "-qam", "reserve")
    git(desk, "push", "-q", "origin", "main")
    for branch, path in (("assignment", assignment), ("chapter", chapter)):
        git(desk, "checkout", "-qb", "claude/" + branch, "main")
        (desk / path).parent.mkdir(parents=True, exist_ok=True)
        (desk / path).write_text("A " + branch + ".\n")
        git(desk, "add", path)
        git(desk, "commit", "-qm", branch)
        git(desk, "push", "-q", "origin", "HEAD")
    git(desk, "checkout", "-q", "main")
    github["pulls"] = [pull(20, "claude/assignment"), pull(30, "claude/chapter")]
    capsys.readouterr()
    w.main(["next", "--lane", "desk-276"])
    out = capsys.readouterr().out
    claim, = w.board()
    assert claim["place"] == 30
    assert claim["assignment_sha"] == git(desk, "rev-parse", "claude/assignment")
    assert claim["shas"][unit] == git(desk, "rev-parse", "claude/chapter")
    assert all(x in out for x in (assignment, chapter, claim["assignment_sha"], claim["shas"][unit]))
    with pytest.raises(SystemExit, match="still holds"):
        w.main(["next", "--lane", "desk-276"])
    git(desk, "checkout", "-qb", "check", "claude/chapter")
    git(desk, "checkout", "claude/assignment", "--", assignment)
    git(desk, "commit", "-qm", "both")
    target = astra.Tree("check").fingerprint(unit)
    report = tmp_path / "report"
    name = claim["name"]
    report.write_text(f"## {astra.NAME} review of {name}\nBoth parts.\n")
    w.main(["post", name, "--report", str(report)])
    record, = astra.records()[0]
    assert record["text"] == target
    assert record["assignment_sha"] == claim["assignment_sha"]
    assert record["text"] != astra.Tree("claude/chapter").fingerprint(unit)
    reply = tmp_path / "reply"
    reply.write_text("## Opus 5.6 answer\n")
    with pytest.raises(SystemExit, match="no assignment"):
        w.main(["answer", name, "--report", str(reply), "--assignment-sha", claim["shas"][unit]])
    w.main(["answer", name, "--report", str(reply), "--sha", claim["shas"][unit],
            "--assignment-sha", claim["assignment_sha"]])
    w.main(["next", "--lane", "desk-276"])
    assert w.board()[-1]["round"] == 2 and w.board()[-1]["assignment_sha"] == claim["assignment_sha"]
    w.main(["renew", name])
    w.main(["post", name, "--settled", "--report", str(report)])
    w.main(["next", "--lane", "desk-276"])
    assert len(w.board()) == 2


def test_desk_lane_never_falls_through_to_another_reader_after_a_wait(desk, github):
    plan = {"first": [], "asked": [], "lanes": {"desk-276": ["reading:dev.a"]}}
    answer = dict(kind="review", state="done", name="ReadPast1", units=["reading:dev.a"], lane="desk-276",
                  at=(w.now() - datetime.timedelta(hours=4)).isoformat(), comment=8, turn=w.ASTRA)
    lib, records = w.Library(), ([], set(), [])
    assert w.choose("review", [answer], lib, plan, records) is None
    assert w.choose("review", [answer], lib, plan, records, "desk-276")["after"] == 8
    assert w.choose("review", [], lib, plan | {"lanes": {"desk-276": []}}, records, "desk-276") is None


def test_a_desk_claim_cannot_be_renewed_or_posted_after_expiry(desk, github, tmp_path, monkeypatch):
    plan = {"skip": [], "asked": [], "lanes": {"desk-276": ["reading:dev.a"]}}
    monkeypatch.setattr(w, "plan", lambda: plan)
    monkeypatch.setattr(w, "note_same", lambda *args: pytest.fail("unrelated equivalence updates"))
    w.main(["next", "--lane", "desk-276"])
    claim, = w.board()
    name = claim["name"]
    base = w.now()
    monkeypatch.setattr(w, "now", lambda: base + datetime.timedelta(hours=2))
    w.main(["renew", name])
    renewed, = w.board()
    assert renewed["comment"] == claim["comment"] and renewed["at"] != claim["at"]
    assert json.loads(w.desk(name).read_text())["at"] == renewed["at"]
    monkeypatch.setattr(w, "now", lambda: base + datetime.timedelta(hours=6))
    with pytest.raises(SystemExit, match="live review"):
        w.main(["renew", name])
    with pytest.raises(SystemExit, match="expired"):
        w.main(["post", name, "--report", str(tmp_path / "not-read")])
    assert not astra.records()[0]


def test_an_incomplete_inquiry_is_not_offered_even_if_one_part_is_in_the_queue(desk, github):
    unit = "inquiry:orphan"
    path = desk / "library/inquiries/orphan/text.md"
    path.parent.mkdir(parents=True)
    path.write_text("A chapter.\n")
    git(desk, "add", "-A")
    git(desk, "commit", "-qm", "chapter only")
    git(desk, "push", "-q", "origin", "main", f"main:{astra.AHEAD.removeprefix('origin/')}")
    library = w.Library()
    assert w.to_review(library, [], ([], set(), []), [unit])["units"] == [unit]
    assert w.to_review(library, [], ([], set(), []), [unit], inquiry_sources={unit: [30, 20]}) is None


def test_pause_is_owner_only_and_resumes_on_newest_board(desk, github):
    def say(issue, command):
        return astra.gh(f"issues/{issue}/comments", {"body": command})
    say(w.BOARDS[0], "/arche pause")
    say(w.BOARD, "/arche resume")["author_association"] = "NONE"
    assert w.status(w.board())["paused"]
    with pytest.raises(SystemExit, match="paused"):
        w.main(["next", "review"])
    assert not w.board()
    say(w.BOARD, "/arche resume")
    assert not w.status(w.board())["paused"]
    assert w.status(w.board())["remaining"] == 2498


def test_explain_uses_the_selector_and_takes_nothing(desk, github, capsys):
    w.main(["board", "--explain", "reading:dev.a"])
    result = json.loads(capsys.readouterr().out)
    assert result["unit"] == "reading:dev.a"
    assert result["reason"] == "eligible"
    assert not w.board()
    assert result["board"] == w.BOARD


def test_pause_after_selection_withdraws_only_new_claim(desk, github):
    astra.gh(f"issues/{w.BOARD}/comments", {"body": "/arche pause"})
    claim = dict(name="New", state="working", units=["reading:dev.a"], kind="review", at=w.now().isoformat())
    with pytest.raises(SystemExit, match="Paused during claim"):
        w.take(claim)
    assert w.board().paused
    assert not w.board()


def test_explain_current_record_and_reservation(desk, github):
    lib = w.Library([])
    unit = "reading:dev.a"
    todo = dict(asked=[], lanes={"courses": [unit]})
    records = ([dict(unit=unit, text=lib.base.fingerprint(unit), sha=lib.base.sha)], set(), [])
    assert w.explain(unit, None, [], lib, todo, records)["reason"] == "reserved or outside lane"
    assert w.explain(unit, "courses", [], lib, todo, records)["reason"] == "reviewed at current revision"


def test_overnight_titles_include_all_drills_without_existing_reservations():
    lanes = json.loads((Path(__file__).parents[1] / w.NOTES / "plan.json").read_text())["lanes"]
    titles = lanes.pop("overnight-474")
    assert len(titles) == len(set(titles)) == 474
    assert [sum(u.startswith(k + ":") for u in titles) for k in ("reading", "page", "inquiry")] == [330, 103, 41]
    units = set(w.with_drills(titles))
    assert len(units) == 907
    assert all(units.isdisjoint(w.with_drills(group)) for group in lanes.values())


def test_overnight_reservation_and_reply_recovery(desk, github):
    lane, unit = "overnight-474", "reading:dev.a"
    plan = {"first": [unit], "asked": [], "lanes": {lane: [unit], "desk-276": []}}
    lib, records = w.Library(), ([], set(), [])
    assert w.choose("review", [], lib, plan, records) is None
    first = w.choose("review", [], lib, plan, records, lane)
    assert first["units"] == [unit, "drills:dev.a"]
    first.update(state="working", at=w.now().isoformat())
    assert w.take(first.copy())
    assert not w.take(first.copy())
    assert w.choose("review", w.board(), lib, plan, records, lane) is None
    held = dict(first, units=["drills:dev.a"], comment=1)
    assert w.choose("review", [held], lib, plan, records, lane) is None
    reply = dict(first, comment=2, state="done", turn=w.ASTRA,
                 at=(w.now() - datetime.timedelta(hours=4)).isoformat())
    assert w.choose("review", [reply], lib, plan, records) is None
    assert w.choose("review", [reply], lib, plan, records, "desk-276") is None
    assert w.choose("review", [reply], lib, plan, records, lane)["after"] == 2
    assert w.choose("review", [dict(reply, lane=None)], lib, plan, records, lane) is None
    assert w.paired_sources({"inquiry_sources": {"inquiry:other": [1, 2]}}, lane) == {}


@pytest.mark.parametrize("step", ["pending", "before discussion", "discussion", "ledger", "final", "answer"])
def test_interrupted_handoff(desk, github, tmp_path, monkeypatch, step):
    name = "ReadDevA1"
    w.main(["next", "review"])
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} review of dev.a\nCheck @someone.\n")
    action = ["post", name, "--report", str(report)]
    if step == "answer":
        w.main(action)
        report.write_text("## Opus 5.6 answer\nFixed.")
        action[0] = "answer"
    real = astra.gh

    def interrupt(path, body=None, method=None):
        text = (body or {}).get("body", "")
        if step == "before discussion" and "-discussion -->" in text:
            raise RuntimeError("interrupted")
        result = real(path, body, method)
        if (method == "PATCH" and step == ("pending" if w.PENDING in text else "final")
                or f"-{step} -->" in text or step == "answer" and "-answer-discussion -->" in text):
            raise RuntimeError("interrupted")
        return result

    monkeypatch.setattr(astra, "gh", interrupt)
    with pytest.raises(RuntimeError, match="interrupted"):
        w.main(action)
    monkeypatch.setattr(astra, "gh", real)
    report.unlink()
    w.desk(name).unlink()
    if step in ("pending", "before discussion", "discussion"):
        assert not astra.records()[0]
    if step != "final":
        assert w.status(w.board())["pending"][0]["name"] == name
        with pytest.raises(SystemExit, match="recover"):
            w.main(["back", name])
        for i in range(102):
            astra.comment(astra.LEDGER, str(i))
        w.main(["recover", name])
    assert not w.status(w.board())["pending"]
    with pytest.raises(SystemExit, match="expected one"):
        w.main(["recover", name])
    posts = "\n".join(c["body"] for c in github[astra.LEDGER])
    assert posts.count("-report-discussion -->") == posts.count("-report-ledger -->") == 1
    assert posts.count("-answer-discussion -->") == int(step == "answer")
    assert w.board()[0]["turn"] == (w.ASTRA if step == "answer" else w.OPUS)


def test_lost_certificate_pr_response(desk, github, tmp_path, monkeypatch):
    w.main(["next", "certify"])
    certificate(desk, "COne1", ["grp.a.p", "grp.b.p"])
    run = w.run
    monkeypatch.setattr(w, "run", lambda *a, **k: "ACCEPTED" if "lean_accept.py" in str(a[1]) else run(*a, **k))
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} certificates: COne1\n")
    real = astra.gh
    pulls = []

    def interrupted(path, body=None, method=None):
        if path == "pulls" and body:
            pulls.append(dict(number=77, body=body["body"], base=dict(ref=body["base"]),
                              head=dict(ref=body["head"], sha=run("git", "rev-parse", "HEAD").strip())))
            raise RuntimeError("lost response")
        if path.startswith("pulls?state=all"):
            return pulls
        return real(path, body, method)

    monkeypatch.setattr(astra, "gh", interrupted)
    with pytest.raises(RuntimeError, match="lost response"):
        w.main(["finish", "COne1", "--report", str(report)])
    w.main(["recover", "COne1"])
    assert w.board()[0]["place"] == 77 and len(pulls) == 1


def test_no_blind_patch_retry(monkeypatch):
    calls = []

    def fail(*args, **kwargs):
        calls.append(args)
        return subprocess.CompletedProcess(args, 1, "", "lost response (HTTP 502)")

    monkeypatch.setattr(subprocess, "run", fail)
    with pytest.raises(RuntimeError, match="502"):
        astra.gh("issues/comments/1", {"body": "change"}, "PATCH")
    assert len(calls) == 1


def test_recovery_refuses_edited_report(desk, github, tmp_path, monkeypatch):
    w.main(["next", "review"])
    report = tmp_path / "report.md"
    report.write_text(f"## {astra.NAME} review of dev.a\nCheck sign.")
    real = astra.gh

    def stop(path, body=None, method=None):
        if "-ledger -->" in (body or {}).get("body", ""):
            raise RuntimeError("no ledger")
        return real(path, body, method)

    monkeypatch.setattr(astra, "gh", stop)
    with pytest.raises(RuntimeError, match="no ledger"):
        w.main(["post", "ReadDevA1", "--report", str(report)])
    github[astra.LEDGER][-1]["body"] = github[astra.LEDGER][-1]["body"].replace("Check sign.", "Fine.")
    with pytest.raises(SystemExit, match="conflicting discussion"):
        w.main(["recover", "ReadDevA1"])
    assert not astra.records()[0]
    assert w.board()[0]["turn"] == w.PENDING


def test_stale_answer_cannot_overwrite_another_turn(desk, github, tmp_path, monkeypatch):
    w.main(["next", "review"])
    path = tmp_path / "report.md"
    path.write_text(f"## {astra.NAME} review of dev.a\nCheck sign.")
    w.main(["post", "ReadDevA1", "--report", str(path)])
    path.write_text("## Opus 5.6 answer\nFirst.")
    action = ["answer", "ReadDevA1", "--report", str(path)]
    real = w.report

    def overlap(*args):
        text = real(*args)
        monkeypatch.setattr(w, "report", real)
        w.main(action)
        return text + " Second."

    monkeypatch.setattr(w, "report", overlap)
    with pytest.raises(SystemExit, match="claim changed"):
        w.main(action)
    assert w.board()[0]["turn"] == w.ASTRA
    assert sum("-answer-discussion -->" in c["body"] for c in github[astra.LEDGER]) == 1


def test_sol_lane_race_after_preflight(desk, github, monkeypatch):
    earlier = dict(name="First1", units=["atom:a"], sol_lane="proofs", kind="certify",
                   state="working", at=w.now().isoformat())
    real = astra.gh

    def race(path, body=None, method=None):
        if body and path == f"issues/{w.BOARD}/comments":
            real(path, {"body": w.written(earlier, "x")})
        return real(path, body, method)

    monkeypatch.setattr(astra, "gh", race)
    assert not w.take(dict(earlier, name="Second1", units=["atom:b"]))
    assert [c["name"] for c in w.board()] == ["First1"]


def test_expired_sol_and_pending_delivery_stay_out_of_first_pass(desk, github):
    import sol_work
    library = w.Library(ours=["grp.a.p", "grp.b.p"])
    old = dict(name="Past1", units=["atom:grp.a.p"], sol_lane="proofs", kind="certify",
               comment=1, state="working", at=(w.now() - datetime.timedelta(hours=4)).isoformat())
    pending = dict(old, name="Pending1", units=["atom:grp.b.p"], comment=2, state="done",
                   turn=w.PENDING, pending={"phase": "report"})
    assert sol_work.select("proofs", library, [old, pending]) is None
    assert w.choose("certify", [old, pending], library, {"asked": []}, None) == w.again(old)
    assert w.certificate_conflict(w.again(old), [dict(old, at=w.now().isoformat()), pending])
    assert w.certificate_conflict(dict(old, name="Fresh1", units=pending["units"]), [old, pending])
