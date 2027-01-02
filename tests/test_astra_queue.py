"""Offline scheduling exercises using only invented items."""

import fcntl
import hashlib

import pytest

from tools import astra_queue as queue


def packet(key, *deps, blocked=None, revision="v1"):
    digest = hashlib.sha256((key + revision).encode()).hexdigest()
    return dict(id=key, unit="unit-" + key, digest=digest, depends_on=list(deps),
                blocked=blocked, source="original")


def freeze(path, packets):
    return queue.update(path, action="freeze", batch="demo", packets=packets)


def test_refill_restart_and_finish(tmp_path):
    path = tmp_path / "queue"
    packets = [packet(str(i)) for i in range(10)]
    state = freeze(path, packets)
    assert path.stat().st_mode & 0o777 == 0o600
    for n in range(10):
        items = state["items"]
        assert [i["slot"] for i in items[n:n+3]] == [(i % 3) + 1 for i in range(n, min(n+3, 10))]
        assert state["counts"]["active"] == min(3, 10-n)
        assert sum(state["counts"].values()) == 10
        assert state == queue.update(path) == freeze(path, packets)
        receipt = items[n]["receipt"]
        state = queue.update(path, action="report", receipt=receipt, report="evidence")
        assert state["counts"]["reported"] == 1
        assert state["counts"]["active"] == min(3, 9-n)
        state = queue.update(path, action="adjudicate", receipt=receipt, reason="recorded")
    assert state["counts"]["adjudicated"] == 10
    assert len({i["receipt"] for i in state["items"]}) == 10


def test_refreeze_and_stale_receipts(tmp_path):
    path = tmp_path / "queue"
    packets = [packet("a"), packet("b", "a"), packet("c", "b"), packet("d"), packet("e")]
    a, b, c, *_ = freeze(path, packets)["items"]
    moved = [dict(p, source="new") for p in packets]
    items = freeze(path, moved[::-1])["items"]
    assert items[:3] == [a, b, c]
    assert items[-1]["packet"] == moved[-1]
    queue.update(path, action="report", receipt=a["receipt"], report="first")
    queue.update(path, action="adjudicate", receipt=a["receipt"], reason="recorded")
    prior = queue.update(path, action="report", receipt=b["receipt"], report="second")
    moved[0] = packet("a", revision="v2")
    state = freeze(path, moved)
    assert state["items"][3:] == prior["items"][3:]
    assert state["counts"]["active"] == 3
    for n, item in enumerate(state["items"][:3]):
        old = prior["items"][n]
        assert item["history"] == [{k: v for k, v in old.items() if k != "history"}]
        assert item["receipt"] != old["receipt"]
        assert item["report"] is None
        with pytest.raises(ValueError):
            queue.update(path, action="report", receipt=old["receipt"], report="late")
    assert queue.update(path) == state


def test_quarantine_propagates_and_survives_freeze(tmp_path):
    path = tmp_path / "queue"
    packets = [packet("a"), packet("b", "a"), packet("c", "b"), packet("d")]
    state = freeze(path, packets)
    receipt = state["items"][0]["receipt"]
    state = queue.update(path, action="quarantine", receipt=receipt, reason="unclear")
    assert state["counts"]["quarantined"] == 3
    assert state["items"][-1]["slot"] == 1
    assert freeze(path, packets) == state
    packets[0] = packet("a", blocked="missing")
    assert freeze(path, packets)["counts"]["quarantined"] == 3
    packets[0] = packet("a", revision="fixed")
    assert freeze(path, packets)["counts"]["quarantined"] == 0


def test_refusals_leave_first_report_intact(tmp_path):
    path = tmp_path / "queue"
    packets = [packet("a")]
    receipt = freeze(path, packets)["items"][0]["receipt"]
    with pytest.raises(ValueError):
        queue.update(path, action="adjudicate", receipt=receipt, reason="early")
    with pytest.raises(ValueError):
        queue.update(path, action="report", receipt=receipt, report=" ")
    state = queue.update(path, action="report", receipt=receipt, report="one")
    for value in ("one", "two"):
        with pytest.raises(ValueError):
            queue.update(path, action="report", receipt=receipt, report=value)
    for invalid in ([], packets * 2, [packet("b")], [packet("a", "missing")]):
        with pytest.raises(ValueError):
            freeze(path, invalid)
    with pytest.raises(ValueError):
        queue.update(path, action="freeze", batch="other", packets=packets)
    assert queue.update(path) == state


def test_concurrent_writer_and_interrupted_save(tmp_path, monkeypatch):
    path = tmp_path / "queue"
    state = freeze(path, [packet("a")])
    receipt = state["items"][0]["receipt"]
    with (tmp_path / "queue.lock").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        assert queue.update(path) == state
        with pytest.raises(ValueError, match="busy"):
            queue.update(path, action="report", receipt=receipt, report="duplicate")

    def interrupt(*args):
        raise OSError("interrupted")

    monkeypatch.setattr(queue.os, "replace", interrupt)
    with pytest.raises(OSError, match="interrupted"):
        queue.update(path, action="report", receipt=receipt, report="attempt")
    assert queue.update(path) == state


def test_corrupt_state_is_never_reinitialized(tmp_path):
    path = tmp_path / "queue"
    packets = [packet("a")]
    receipt = freeze(path, packets)["items"][0]["receipt"]
    damaged = path.read_text().replace(receipt, "oops")
    path.write_text(damaged)
    with pytest.raises(ValueError):
        queue.update(path)
    with pytest.raises(ValueError):
        freeze(path, packets)
    assert path.read_text() == damaged
