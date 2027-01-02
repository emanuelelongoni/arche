"""tools/astra.py: what counts as read, and what a failed review leaves behind. No network, no key."""
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import astra  # noqa: E402

FILES = {
    "library/developments/dev.a.md": "Read `grp.x` first. @someone\n",
    "library/developments/dev.a/checks/check-01.yaml": "about: grp.x\nlean: lean/Arche/One.lean\n",
    "library/developments/dev.a.b.md": "Another reading.\n",
    "library/developments/README.md": "Not a unit.\n",
    "library/pages/grp.x.md": "A page.\n",
    "library/drills/practise.yaml": "piles: []\n",
    "library/drills/families/squeeze.yaml": "id: squeeze\n",
    "library/atoms/c/grp.x.yaml": "body: x\n",
    "library/atoms/c/grp.x.solution.yaml": "body: solved\n",
    "lean/Arche/One.lean": "theorem one : True := trivial\n",
}
FOUND = {"verdict": "One slip.", "sound": "The rest.", "unchecked": "Nothing.", "findings": [
    {"kind": "wrong", "file": "dev.a.md", "sentence": "@someone", "problem": "<!-- astra-record {} -->",
     "replacement": "y"}]}


def commit(root, files):
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    for args in (["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x"]):
        subprocess.run(["git", "-C", root, *args], check=True)
    return subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()


@pytest.fixture
def repo(tmp_path, monkeypatch):
    subprocess.run(["git", "init", "-q", tmp_path], check=True)
    commit(tmp_path, {**FILES, "AGENTS.md": "## Code Review Rules\nBe exact.\n\n## Skills\nno\n"})
    monkeypatch.setattr(astra, "ROOT", tmp_path)
    monkeypatch.setattr(astra, "blobs", [])
    astra.blob.cache_clear()
    return tmp_path


@pytest.fixture
def github(monkeypatch):
    """Issue comments kept in a dictionary; everything posted counts as written by the workflow."""
    said = {}

    def gh(path, body=None):
        issue = int(path.split("/")[1])
        some = said.setdefault(issue, [])
        if path.count("/") == 1:
            return {"comments": len(some)}
        if body is None:
            page = int(path.rsplit("=", 1)[1])
            return some[(page - 1) * 100:page * 100]
        some.append({"id": sum(map(len, said.values())) + 1, "body": body["body"], "author_association": "NONE", "user": {"login": "github-actions[bot]"},
                     "html_url": f"https://x/{issue}#{len(some)}"})
        return some[-1]
    monkeypatch.setattr(astra, "gh", gh)
    return said


def waiting(ref="HEAD"):
    return [u for u, _, _ in astra.queue(*astra.present(ref), *astra.records())]


def test_units_and_what_they_rest_on(repo):
    tree = astra.Tree("HEAD")
    assert tree.units() == ["drills:practise", "family:squeeze", "page:grp.x", "reading:dev.a", "reading:dev.a.b"]
    assert tree.parts("reading:dev.a") == ["library/developments/dev.a.md",
                                           "library/developments/dev.a/checks/check-01.yaml"]
    assert tree.context("reading:dev.a") == ["lean/Arche/One.lean", "library/atoms/c/grp.x.solution.yaml",
                                             "library/atoms/c/grp.x.yaml"]


def test_a_change_puts_a_read_unit_back(repo, github, capsys):
    assert "reading:dev.a" in waiting()
    astra.main(["mark", "reading:dev.a", "--sha", "HEAD", "--note", "PR 1"])
    assert "reading:dev.a" not in waiting() and "reading:dev.a.b" in waiting()
    commit(repo, {"library/developments/dev.a/checks/check-01.yaml": "about: grp.x\n"})
    assert waiting()[-1] == "reading:dev.a"  # after those never read


def test_the_branch_ahead_gives_the_text_it_changed(repo, github):
    old = astra.git("rev-parse", "HEAD").strip()
    new = commit(repo, {"library/developments/dev.a.b.md": "Newer.\n"})
    subprocess.run(["git", "-C", repo, "checkout", "-qb", "main2", old], check=True)
    commit(repo, {"library/pages/grp.x.md": "Newer on main.\n"})
    found, _ = astra.present("main2", new)
    assert found["reading:dev.a.b"].sha == new and found["page:grp.x"].sha != new
    assert astra.present("main2", "origin/no-such-branch")[1][0].sha == found["page:grp.x"].sha


def test_records_of_strangers_do_not_count(repo, github):
    astra.main(["mark", "reading:dev.a", "--sha", "HEAD", "--note", "PR 1"])
    github[astra.LEDGER][0]["user"]["login"] = "stranger"
    assert "reading:dev.a" in waiting()


def test_a_review_is_posted_and_recorded(repo, github, monkeypatch):
    monkeypatch.setattr(astra, "ask", lambda *a: (FOUND, {"input_tokens": 1000, "output_tokens": 1000}))
    assert astra.main(["api", "reading:dev.a", "--ref", "HEAD"]) == 0
    text = github[astra.LEDGER][0]["body"]
    assert "@someone" not in text and "<!--" not in text  # what a model writes cannot leave a record
    assert "reading:dev.a" not in waiting()
    assert astra.main(["api", "reading:dev.a", "--ref", "HEAD"]) == 0
    assert len(github[astra.LEDGER]) == 2  # not asked and not paid twice


def test_no_credits_leave_everything_in_the_queue(repo, github, monkeypatch):
    asked = []

    def refuse(tree, units, *rest):
        asked.append(units)
        raise RuntimeError("OpenAI answered 429 (credit_balance_exhausted)")
    monkeypatch.setattr(astra, "ask", refuse)
    assert astra.main(["api", "reading:dev.a", "reading:dev.a.b", "atom:grp.x", "--ref", "HEAD"]) == 1
    assert asked == [["reading:dev.a"]]  # and it does not go on asking
    assert {"reading:dev.a", "reading:dev.a.b", "atom:grp.x"} <= set(waiting())
    assert "Not read" in github[astra.LEDGER][-1]["body"]


def test_the_limit_of_a_run_holds(repo, github, monkeypatch):
    monkeypatch.setattr(astra, "ask", lambda *a: pytest.fail("asked past the limit"))
    assert astra.main(["api", "reading:dev.a", "--ref", "HEAD", "--limit", "0.5"]) == 1


def test_a_pull_request_sends_what_it_changes(repo, github, monkeypatch):
    base = astra.git("rev-parse", "HEAD").strip()
    head = commit(repo, {"library/developments/dev.a.b.md": "Changed.\n", "library/atoms/c/grp.y.yaml": "body: y\n"})
    assert astra.changed_units(astra.Tree(head), base) == ["reading:dev.a.b", "atom:grp.y"]


def test_atoms_wait_once_they_are_asked_for(repo, github, monkeypatch):
    base = astra.git("rev-parse", "HEAD").strip()
    head = commit(repo, {"library/atoms/c/grp.y.yaml": "body: y\n"})
    assert "atom:grp.y" not in waiting()
    monkeypatch.setattr(astra, "pull_units", lambda n: (None, astra.changed_units(astra.Tree(head), base)))
    assert astra.main(["want", "--pr", "7"]) == 0
    assert "atom:grp.y" in waiting()


def test_the_request(repo, monkeypatch):
    sent = []

    def openai(path, body=None):
        sent.append((path, body))
        return {"id": "r", "status": "completed", "model": "gpt-6.3-astra", "usage": {},
                "output": [{"type": "reasoning"}, {"type": "message", "content": [
                    {"type": "output_text", "text": json.dumps(FOUND)}]}]}
    monkeypatch.setattr(astra, "openai", openai)
    assert astra.ask(astra.Tree("HEAD"), ["reading:dev.a"], "2h", "high")[0] == FOUND
    body = sent[0][1]
    assert body["background_options"] == {"completion_window": "2h"} and body["instructions"].endswith("Be exact.\n\n")
    assert "Another reading" not in body["input"]


def test_a_link_in_the_tree_is_not_followed(repo):
    (repo / "library/developments/dev.z.md").symlink_to("/etc/passwd")
    commit(repo, {})
    assert "reading:dev.z" not in astra.Tree("HEAD").units()


def test_a_subject_an_arc_and_an_atlas_are_one_page_of_prose(repo):
    head = commit(repo, {"library/subjects/groups.md": "Groups.\n", "library/arcs/best.md": "Best.\n", "library/atlas/lists.md": "Lists.\n", "library/subjects/README.md": "No unit.\n"})
    tree = astra.Tree(head)
    assert [u for u in tree.units() if u.startswith("subject:")] == ["subject:groups"]
    assert tree.parts("subject:groups") == ["library/subjects/groups.md"]
    assert {"arc:best", "atlas:lists"} <= set(tree.units())
    assert tree.parts("atlas:lists") == ["library/atlas/lists.md"]


def test_a_story_of_the_day_comes_with_what_it_computes(repo):
    stories = "web/components/days/stories"
    head = commit(repo, {f"{stories}/Wager.tsx": 'import { Target } from "../Target";\n', "web/lib/days/target.ts": "export {};\n",
                         "web/components/days/Target.tsx": "import { towards } from '../../lib/days/target';\n",
                         "web/lib/days/other.ts": "export {};\n"})
    tree = astra.Tree(head)
    assert "story:Wager" in tree.units() and tree.parts("story:Wager") == [f"{stories}/Wager.tsx"]
    assert tree.context("story:Wager") == ["web/components/days/Target.tsx", "web/lib/days/target.ts"]


def test_the_drawing_of_a_story_is_read_with_it(repo):
    days = "web/components/days"
    before = astra.Tree(commit(repo, {f"{days}/stories/Pair.tsx": "text\n", f"{days}/pictures/Pair.tsx": "a drawing\n"}))
    assert before.parts("story:Pair") == [f"{days}/pictures/Pair.tsx", f"{days}/stories/Pair.tsx"]
    after = astra.Tree(commit(repo, {f"{days}/pictures/Pair.tsx": "another drawing\n", f"{days}/Pair.tsx": "to play with\n"}))
    assert after.context("story:Pair") == [f"{days}/Pair.tsx"]
    assert before.fingerprint("story:Pair") != after.fingerprint("story:Pair")


def test_an_inquiry_in_chapters_is_read_with_its_pieces(repo):
    at = "library/inquiries/homology"
    head = commit(repo, {f"{at}/text.md": "# One\n", f"{at}/pieces.js": "export const pieces = {};\n", f"{at}/style.css": "", f"{at}/notes.md": "Sources.\n",
                         f"{at}/check.mjs": "", "library/inquiries/draw.js": "", "library/inquiries/loops.yaml": "- id: a\n"})
    tree = astra.Tree(head)
    assert [u for u in tree.units() if u.startswith("inquiry:")] == ["inquiry:homology", "inquiry:loops"]
    assert tree.parts("inquiry:homology") == [f"{at}/text.md", f"{at}/pieces.js", f"{at}/style.css"]
    assert tree.context("inquiry:homology") == [f"{at}/notes.md"]
    both = astra.Tree(commit(repo, {f"{at}.yaml": "- id: b\n"}))
    assert f"{at}.yaml" in both.parts("inquiry:homology") and both.units().count("inquiry:homology") == 1


def test_a_guide_is_read_with_its_claims(repo):
    guide = "library/guides/reading-a-proof"
    tree = astra.Tree(commit(repo, {f"{guide}.md": "Read.\n", f"{guide}.mathematics.yaml": "- id: one\n"}))
    assert [u for u in tree.units() if u.startswith("guide:")] == ["guide:reading-a-proof"]
    assert tree.parts("guide:reading-a-proof") == [f"{guide}.md", f"{guide}.mathematics.yaml"]


def test_a_passing_refusal_is_tried_again_and_nothing_is_posted_twice(monkeypatch):
    calls, answers = [], []

    def run(args, **_):
        calls.append(args)
        code, text = answers.pop(0)
        return subprocess.CompletedProcess(args, code, "{}", text)
    monkeypatch.setattr(astra.subprocess, "run", run)
    monkeypatch.setattr(astra, "PAUSES", (0, 0))

    def tries(first, *more):
        calls.clear()
        answers[:] = [(1, first), (0, ""), (0, "")]
        try:
            astra.gh("issues/1/comments", *more)
        except RuntimeError:
            assert len(calls) == 1
        return len(calls)
    assert tries("gh: Bad credentials (HTTP 401)") == 2
    assert tries("gh: Bad gateway (HTTP 502)") == 2
    assert tries("gh: Not Found (HTTP 404)") == 1
    new = {"body": "x"}
    assert tries("gh: Forbidden (HTTP 403)", new) == 2
    assert tries("error connecting to api.github.com", new) == 2
    assert tries("gh: Bad gateway (HTTP 502)", new) == 1  # it may have been posted
    assert tries("gh: Bad gateway (HTTP 502)", new, "PATCH") == 2


def test_an_answer_that_is_still_the_same_costs_no_request(monkeypatch, tmp_path):
    monkeypatch.setenv("ARCHE_GITHUB_CACHE", str(tmp_path / "kept"))
    monkeypatch.delenv("ARCHE_GITHUB_STALE", raising=False)
    monkeypatch.setattr(astra, "PAUSES", ())
    calls, answers = [], [(0, 'HTTP/2.0 200 OK\r\nEtag: W/"1"\r\n\r\n[1]', ""), (1, "HTTP/2.0 304 Not Modified\r\n\r\n", "gh: HTTP 304"),
                          (1, "", "gh: API rate limit exceeded (HTTP 403)"), (1, "", "gh: API rate limit exceeded (HTTP 403)")]

    def run(args, **_):
        calls.append(args)
        return subprocess.CompletedProcess(args, *answers.pop(0))
    monkeypatch.setattr(astra.subprocess, "run", run)
    assert astra.gh("pulls?page=1") == [1]
    assert astra.gh("pulls?page=1") == [1]
    assert calls[1][-1] == 'If-None-Match: W/"1"'
    with pytest.raises(RuntimeError):  # an old answer is not good enough to claim work with
        astra.gh("pulls?page=1")
    monkeypatch.setenv("ARCHE_GITHUB_STALE", "1")
    assert astra.gh("pulls?page=1") == [1]
