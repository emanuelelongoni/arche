import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent.parent / "tools"))
import board_snapshot as snap  # noqa: E402


def test_incremental_matches_full_after_edit_delete_and_rollover(monkeypatch):
    now = datetime.now(timezone.utc).replace(microsecond=0)
    state = {1: {11: "old", 12: "kept"}, 2: {21: "new"}, 3: {}}
    calls = []

    def comments(n, since=None):
        calls.append((n, since))
        for key, value in state[n].items():
            if not since or key != 12:
                yield dict(id=key, body=value, updated_at=now.isoformat())

    monkeypatch.setattr(snap, "comments", comments)
    monkeypatch.setattr(snap.astra, "gh", lambda route: {"comments": len(state[int(route.split("/")[1])])})
    monkeypatch.setattr(snap.astra, "LEDGERS", (3,))
    monkeypatch.setattr(snap, "BOARDS", (1,))
    first = snap.collect({}, now)
    state[1][11] = "edited"
    monkeypatch.setattr(snap, "BOARDS", (1, 2))
    second = snap.collect(first, now + timedelta(minutes=30))
    assert second["1"]["items"][0]["body"] == "edited"
    assert (2, None) in calls
    assert any(n == 1 and since for n, since in calls)
    del state[1][11]
    state[1][13] = "replacement"
    third = snap.collect(second, now + timedelta(hours=1))
    full = snap.collect({}, now + timedelta(hours=1), True)
    assert {k: v["items"] for k, v in third.items()} == {k: v["items"] for k, v in full.items()}
    assert snap.collect(third, now + timedelta(hours=8)) == snap.collect({}, now + timedelta(hours=8))


def test_unstable_count_fails(monkeypatch):
    monkeypatch.setattr(snap, "comments", lambda n: iter(()))
    monkeypatch.setattr(snap.astra, "gh", lambda _: {"comments": 1})
    with pytest.raises(RuntimeError, match="Unstable"):
        snap.refresh(1, {}, datetime.now(timezone.utc))
