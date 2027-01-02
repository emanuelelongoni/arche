"""Offline batch failures using independent child commits in a disposable repository."""

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest


def reading(i):
    return f"library/developments/dev.r{i}.md"


def title(i, text=None):
    if i >= 50:
        chapter = f"library/inquiries/q{i}"
        files = {f"{chapter}/{path}": "fixture" for path in
                 ("text.md", "notes.md", "pieces.js", "math.js", "style.css", "check.mjs", "mathematics.yaml")}
        files[chapter + ".yaml"] = "".join(
            f"- {{id: part{n}, title: Try, question: Compare, good: [reason]}}\n" for n in (1, 2))
        return files
    return {reading(i): text or f"# Reading {i}\n",
            f"library/drills/dev.r{i}.yaml": "piles: [{name: demo, items: [{id: question}]}]"}


@pytest.fixture
def repo(tmp_path, monkeypatch):
    root = tmp_path / "repo"
    root.mkdir()
    for key in list(os.environ):
        if key not in {"PATH", "LANG"}:
            monkeypatch.delenv(key)
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "tools"))

    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args], text=True).strip()

    git("init", "-q")
    git("config", "user.name", "Fixture")
    git("config", "user.email", "fixture@example.invalid")

    def commit(parent, edits):
        git("read-tree", parent or "--empty")
        for path, text in edits.items():
            file = root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(text)
            git("add", "--", path)
        parents = ["-p", parent] if parent else []
        return git("commit-tree", git("write-tree"), *parents, "-m", "fixture")

    def batch(n):
        base = commit(None, {"context.md": "first"})
        items = []
        for i in range(n):
            head = commit(base, title(i))
            unit = f"reading:dev.r{i}" if i < 50 else f"inquiry:q{i}"
            items.append(dict(id=f"r{i}", unit=unit, source=head,
                              pr=100 + i, base=base, base_ref="series"))
        return dict(batch="series", source=base, items=items,
                    umbrella=dict(pr=99, branch="series", draft=True))

    import astra
    import astra_batch as b

    monkeypatch.setattr(astra, "ROOT", root)
    monkeypatch.setattr(astra, "blobs", [])
    astra.blob.cache_clear()
    return b, batch, commit


def active(state):
    slots = [item for item in state["items"] if item["slot"] is not None]
    assert len(slots) == len({i["slot"] for i in slots}) == 3
    assert len({i["receipt"] for i in slots if i["receipt"]}) == 3
    return slots


def test_resume_and_reject_duplicate_delivery(repo, tmp_path):
    b, batch, commit = repo
    path = tmp_path / "state.json"
    spec = batch(57)
    initial = b.run(path, "freeze", spec=spec)
    assert len({i["id"] for i in initial["items"]}) == 57
    assert all(i["packet"]["blocked"] is None for i in initial["items"])
    first, second, third = active(initial)
    receipt = first["receipt"]
    sent = b.run(path, "report", receipt=receipt, report="synthetic finding")
    assert sent["counts"]["reported"] == 1
    assert {second["receipt"], third["receipt"]} < {i["receipt"] for i in active(sent)}

    # Lose the controller process just after delivery, before the worker gets an ACK.
    status = [sys.executable, b.__file__, "--state", path, "status"]
    assert json.loads(subprocess.check_output(status, cwd=tmp_path)) == b.summary(sent)
    saved = json.loads(subprocess.check_output([*status, receipt], cwd=tmp_path))
    assert saved["report"] == "synthetic finding" and saved["receipt"] == receipt
    for report in ("synthetic finding", "changed finding"):
        with pytest.raises(ValueError):
            b.run(path, "report", receipt=receipt, report=report)
    assert b.run(path, "status") == sent
    done = b.run(path, "adjudicate", receipt=receipt, reason="inspected")
    assert done["counts"]["adjudicated"] == 1
    assert active(done) == active(sent)
    held = b.run(path, "quarantine", receipt=second["receipt"], reason="missing source")
    assert second["id"] not in {i["id"] for i in active(held)}
    with pytest.raises(ValueError):
        b.run(path, "report", receipt=second["receipt"], report="after quarantine")
    assert b.run(path, "status") == held
    while held["counts"]["active"]:
        ticket = next(i for i in held["items"] if i["slot"])
        held = b.run(path, "report", receipt=ticket["receipt"], report="simulation")
        assert sum(held["counts"].values()) == 57
        assert held["counts"]["active"] == min(3, 55 - held["counts"]["reported"])
    assert held["counts"]["reported"] == 55
    assert len({i["receipt"] for i in held["items"]}) == 57
    combined = commit(spec["source"], {k: v for n in range(57) for k, v in title(n).items()})
    checked = b.run(path, "recheck", spec=spec, combined=combined)
    assert checked["items"] == held["items"] and not checked["snapshot"]["outside_packets"]


def test_refreeze_invalidates_dependency_chain(repo, tmp_path):
    b, batch, commit = repo
    spec = batch(4)
    one, two, three, _ = spec["items"]
    two["depends_on"] = [one["id"]]
    three["depends_on"] = [two["id"]]
    path = tmp_path / "state.json"
    old = b.run(path, "freeze", spec=spec)
    receipt = next(i["receipt"] for i in old["items"] if i["id"] == one["id"])
    assert receipt
    one["source"] = commit(spec["source"], title(0, "replacement"))
    new = b.run(path, "freeze", spec=spec)
    before = {i["id"]: i["packet"]["digest"] for i in old["items"]}
    changed = {i["id"] for i in new["items"] if before[i["id"]] != i["packet"]["digest"]}
    assert changed == {"r0", "r1", "r2"}
    with pytest.raises(ValueError):
        b.run(path, "report", receipt=receipt, report="late")
    assert b.run(path, "status") == new


@pytest.mark.parametrize("fault", [
    "published", "wrong_base", "wrong_branch", "unrelated", "missing", "duplicate", "cross_edit",
    "unknown_head", "separate_drills",
])
def test_bad_child_is_never_dispatched(repo, fault):
    b, batch, commit = repo
    spec = batch(2)
    item, peer = spec["items"]
    if fault == "published":
        spec["umbrella"]["draft"] = False
    elif fault == "wrong_base":
        item["base"] = peer["source"]
    elif fault == "wrong_branch":
        item["base_ref"] = "elsewhere"
    elif fault == "unrelated":
        item["source"] = commit(None, {"context.md": "first", **title(0, "orphan")})
    elif fault == "missing":
        item["references"] = ["absent.md"]
    elif fault == "unknown_head":
        item["source"] = "0" * 40
    elif fault == "separate_drills":
        item["unit"] = "drills:dev.r1"
    elif fault == "duplicate":
        spec["items"].append(dict(item, id="copy"))
    elif fault == "cross_edit":
        item["source"] = commit(item["source"], {reading(1): "other child's file"})
    packets = b.freeze(spec)
    assert {p["id"] for p in packets} == {i["id"] for i in spec["items"]}
    assert all(p["blocked"] for p in packets if p["id"] != peer["id"])
    if fault == "published":
        assert all(p["blocked"] for p in packets)
    else:
        assert not packets[1]["blocked"]


def test_combined_tree_drift(repo, tmp_path):
    b, batch, commit = repo
    spec = batch(3)
    spec["items"][0]["references"] = ["context.md"]
    path = tmp_path / "queue"
    original = b.run(path, "freeze", spec=spec)["items"]
    combined = commit(spec["source"], {
        **title(0), **title(1, "wrong"), **title(2), "extra": "unmapped",
        "context.md": "revised",
    })
    checked = b.run(path, "recheck", spec=spec, combined=combined)
    assert checked["snapshot"]["outside_packets"] == ["extra"]
    changed, blocked, same = checked["items"]
    assert blocked["status"] == "quarantined"
    assert changed["packet"]["digest"] != original[0]["packet"]["digest"]
    assert changed["receipt"] != original[0]["receipt"] and changed["packet"]["combined"] == combined
    assert same == original[2]


def test_reuse_and_local_gaps(repo):
    b, _, commit = repo
    base = commit(None, {**title(0), **title(1, "[absent](/read/dev.gone)"),
                         "library/inquiries/short/text.md": "chapter", reading(2): "without drills"})
    items = [dict(id="chapter", unit="inquiry:short"),
             *(dict(id=f"r{i}", unit=f"reading:dev.r{i}") for i in range(3))]
    spec = dict(batch="either", source=base, items=items)
    chapter, reused, linked, unpaired = b.freeze(spec)
    assert "assignment" in chapter["blocked"] and "dev.gone" in linked["blocked"]
    assert "drills" in unpaired["blocked"] and not reused["blocked"]
    assert not reused["pr"] and set(reused["assigned"]) == title(0).keys()
    spec["umbrella"] = dict(pr=1, branch="topic", draft=True)
    assert not b.freeze(spec)[1]["blocked"]
    items.append(dict(id="duplicate", unit=reused["unit"], pr=2, base=base, base_ref="topic",
                      source=commit(base, title(0, "edit"))))
    assert all(p["blocked"] for p in b.freeze(spec))


def test_isolated_export_and_discussion_revision(repo, tmp_path):
    b, batch, _ = repo
    spec = batch(4)
    ref = dict(type="end", ref="discussion:One", sha256="a" * 64, text_sha256="b" * 64,
               fresh=True, complete=True, delivered=True, missing=[],
               changed=dict(added=[], edited=[], deleted=[], claim=False))
    spec["items"][0].update(claim_id=12, discussion=ref)
    path, folder = tmp_path / "queue", tmp_path / "one"
    state = b.run(path, "freeze", spec=spec)
    old = state["items"][0]["receipt"]
    b.export(state, old, folder)
    ticket = json.loads((folder / "packet.json").read_text())
    p = ticket["packet"]
    assert ticket["authority"] == "none" and ticket["receipt"] == old
    assert p["discussion"]["sha256"] == ref["sha256"] and p["claim_id"] == 12
    peer = spec["items"][1]
    other = dict(peer, claim_id=12, discussion=dict(ref, ref="discussion:Two"))
    assert [bool(p["blocked"]) for p in b.freeze(dict(spec, items=[spec["items"][0], other]))] == [True, True]
    assert p["source"] == spec["items"][0]["source"] and p["base"] == spec["source"]
    assert set(title(0)) == {f.relative_to(folder / "files").as_posix() for f in folder.rglob("*")
                             if f.is_file() and f.name != "packet.json"}
    with pytest.raises(FileExistsError):
        b.export(state, old, folder)
    ref["sha256"] = "c" * 64
    current = b.run(path, "freeze", spec=spec)
    assert current["items"][0]["receipt"] != old
    with pytest.raises(ValueError):
        b.export(current, old, tmp_path / "stale")
    ref["fresh"] = False
    assert b.run(path, "freeze", spec=spec)["items"][0]["status"] == "quarantined"
    ref.update(fresh=True, delivered=False)
    assert b.freeze(spec)[0]["blocked"]
    spec["umbrella"]["draft"] = False
    assert b.run(path, "freeze", spec=spec)["counts"]["quarantined"] == 4
