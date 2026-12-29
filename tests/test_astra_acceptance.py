"""Offline examples of settled discussions with further evidence."""
import json
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).parent.parent / "tools"))
import astra_acceptance as check  # noqa: E402
import astra_work as work  # noqa: E402


HEADS = {"codex/cert-p": "proposal", "writer": "base", "writer/attach": "attached"}
PATH = "lean/Arche/Lessons/Astra/P/Numbers.lean"
DECL = "Arche.Lessons.Astra.P.Numbers.whatIsLeft"
FILE = "library/drills/test.yaml"
TARGET = FILE + "#what-is-left"


def source():
    def read(name):
        if name == check.INDEX:
            return "import Arche.Lessons.Astra.P.Numbers\n"
        return yaml.safe_dump([{"id": "what-is-left", "lean": dict(
            path=PATH, declaration=DECL, status="certified")}])
    return SimpleNamespace(read=read, files={PATH: "old", FILE: "yaml", check.INDEX: "index"}, atoms={})


def test_replacement_at_same_declaration_and_missing_import():
    tree = source()
    assert check.inspect(tree, TARGET, PATH, DECL, "new") == "linked, module changed"
    assert check.inspect(tree, TARGET, PATH, DECL, "old") == "linked"
    assert check.inspect(tree, TARGET, PATH, "Other", "old") == "link absent or different"
    del tree.files[check.INDEX]
    assert check.inspect(tree, TARGET, PATH, DECL, "old") == "import missing"


def test_only_the_target_with_a_link_counts():
    tree = source()
    assert check.inspect(tree, FILE+"#sibling", PATH, DECL, "old") == "link absent or different"
    assert check.inspect(tree, "asked#x", PATH, DECL, "old") == "manual"
    del tree.files[PATH]
    assert check.inspect(tree, TARGET, PATH, DECL, "new") == "module absent"


@pytest.fixture
def case(monkeypatch):
    claim = dict(comment=1, name="P", place=3119, turn="closed", state="done", kind="certify")
    pr = dict(number=3119, head=dict(ref="codex/cert-p", sha="proposal"), base=dict(ref="writer", sha="base"))
    monkeypatch.setattr(check, "available", lambda sha: bool(sha) and sha != "missing")
    monkeypatch.setattr(check, "object_at", lambda sha, path: sha if path.endswith(".txt") else "old")
    monkeypatch.setattr(check.astra, "Tree", lambda sha: source())
    manifest = f"{TARGET} | {PATH} | {DECL} | scope\n{FILE}#sibling | {PATH} | Other | scope"
    def git(*args):
        assert args == ("show", "proposal:lean/Arche/Lessons/Astra/P/certificates.txt")
        return manifest
    monkeypatch.setattr(check.astra, "git", git)
    return claim, pr


def test_board_reads_without_refresh_or_claim(case, monkeypatch, capsys):
    claim, pr = case
    monkeypatch.setattr(check, "remote_heads", lambda: HEADS)
    monkeypatch.setattr(work, "board", lambda: [claim])
    monkeypatch.setattr(work, "pulls_open", lambda: [pr])
    monkeypatch.setattr(work, "refresh", lambda: pytest.fail("unexpected fetch"))
    assert work.main(["board", "--acceptance"]) == 1
    data = json.loads(capsys.readouterr().out)
    assert data["awaiting_acceptance"] == {"3119": [FILE+"#sibling"]}
    assert data["incomplete_prs"] == []


def test_live_turns_are_separate(case):
    claim, pr = case
    assert check.report([dict(claim, turn="Opus 5.6")], [pr], HEADS) == []
    active = dict(claim, after=1, comment=2, state="working")
    assert check.report([claim, active], [pr], HEADS) == []


def test_dedicated_pr_and_ambiguous_sources(case):
    claim, pr = case
    other = dict(pr, number=3193, head=dict(ref="writer/attach", sha="attached"))
    row, = check.report([claim], [pr, other], HEADS)
    assert (row["receiving_pr"], row["source"]) == (3193, "attached")
    row, = check.report([claim], [pr, other, dict(other, number=3194)], HEADS)
    assert row["unknown"] == "multiple receiving PRs"
    assert not row["targets"]


def test_unavailable_revision_is_incomplete(case):
    claim, pr = case
    assert check.show([claim], [pr], dict(HEADS, writer="missing")) == 2


def test_receiving_branch_advanced_since_pr_base(case, monkeypatch):
    claim, pr = case
    def tree(revision):
        assert revision == "with-attachments"
        return source()
    monkeypatch.setattr(check.astra, "Tree", tree)
    row, = check.report([claim], [pr], dict(HEADS, writer="with-attachments"))
    assert row["source"] == "with-attachments"
    assert row["targets"][TARGET] == "linked"


def test_unchecked_followup_does_not_create_false_backlog(case, capsys):
    claim, pr = case
    other = dict(pr, number=3193, head=dict(ref="unavailable", sha="missing"))
    assert check.show([claim], [pr, other], HEADS) == 2
    data = json.loads(capsys.readouterr().out)
    assert data["outstanding_targets"] == 0
    assert data["checked"][0]["unchecked_prs"] == [3193]
