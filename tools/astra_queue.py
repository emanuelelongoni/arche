"""One private, local coordinator file. Receipts confer no board authority."""

from collections import Counter, defaultdict
import fcntl
import hashlib
import json
import os
from pathlib import Path
import secrets
from tempfile import NamedTemporaryFile


STATUSES = ("ready", "active", "reported", "adjudicated", "quarantined")


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _affected(packets, roots):
    """Include indirect dependants even when a cycle or diamond is present."""
    children = defaultdict(list)
    for packet in packets:
        for dep in packet["depends_on"]:
            children[dep].append(packet["id"])
    affected = set(roots)
    pending = list(affected)
    while pending:
        for child in children[pending.pop()]:
            if child not in affected:
                affected.add(child)
                pending.append(child)
    return affected


def _new(packet, prior=None, blocked=None):
    history = []
    if prior:
        snapshot = prior.copy()
        history = snapshot.pop("history") + [snapshot]
    return dict(id=packet["id"], packet=packet, history=history, receipt=None, report=None,
                slot=None, reason=blocked, status="quarantined" if blocked else "ready")


def _freeze(batch, packets, state):
    if not _text(batch) or not isinstance(packets, list) or not packets:
        raise ValueError("freeze needs a batch name and packets")
    by_id = {}
    for packet in packets:
        if (not isinstance(packet, dict) or not _text(packet.get("id"))
                or not _text(packet.get("digest")) or not isinstance(packet.get("depends_on"), list)
                or not all(map(_text, packet["depends_on"])) or packet["id"] in by_id):
            raise ValueError("invalid or duplicate packet")
        by_id[packet["id"]] = packet
    if any(dep not in by_id for p in packets for dep in p["depends_on"]):
        raise ValueError("unknown dependency")
    old = {item["id"]: item for item in state["items"]} if state else {}
    if state and old.keys() != by_id.keys():
        raise ValueError("item IDs are frozen")

    keys = ("digest", "depends_on", "blocked", "unit", "claim_id")
    changed = _affected(packets, (
        key for key, p in by_id.items()
        if key not in old or any(p.get(k) != old[key]["packet"].get(k) for k in keys)
    ))
    items = []
    for key in old or by_id:
        packet = by_id[key]
        if key in changed:
            items.append(_new(packet, old.get(key), packet.get("blocked")))
        else:
            # Keep the exact source originally issued under this receipt.
            item = old[key]
            if not item["receipt"]:
                item["packet"] = packet
            items.append(item)
    return dict(batch=batch, items=items)


def _transition(items, action, receipt, report, reason):
    item = next((i for i in items if i["receipt"] == receipt), None)
    if not _text(receipt) or item is None:
        raise ValueError("missing or stale receipt")
    if action == "report" and item["status"] == "active" and _text(report):
        item.update(status="reported", report=report, slot=None)
    elif action == "adjudicate" and item["status"] == "reported" and _text(reason):
        item.update(status="adjudicated", reason=reason)
    elif action == "quarantine" and item["status"] in ("active", "reported") and _text(reason):
        item.update(status="quarantined", reason=reason, slot=None)
    else:
        raise ValueError(f"invalid {action} for {item['status']} item or missing report/reason")


def _schedule(state):
    items = state["items"]
    held = _affected((i["packet"] for i in items),
                     (i["id"] for i in items if i["status"] == "quarantined"))
    for n, item in enumerate(items):
        if item["id"] in held and item["status"] != "quarantined":
            if item["receipt"]:
                items[n] = _new(item["packet"], item, "dependency quarantined")
            else:
                item.update(status="quarantined", reason="dependency quarantined")
    busy = {i["slot"] for i in items}
    free = (n for n in range(1, 4) if n not in busy)
    ready = (i for i in items if i["status"] == "ready")
    for slot, item in zip(free, ready):
        item.update(status="active", slot=slot, receipt=secrets.token_hex(16))
    counts = Counter(i["status"] for i in items)
    state["counts"] = {s: counts[s] for s in STATUSES}


def digest(state):
    # Detect accidental edits or corruption. This file must be in a trusted directory.
    return hashlib.sha256(json.dumps(state, sort_keys=True, allow_nan=False).encode()).hexdigest()


def _save(path, state):
    with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(json.dumps(dict(state, checksum=digest(state))).encode())
            tmp.flush()
            os.fsync(tmp.fileno())
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)
    directory = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def _read(path, batch):
    if path.is_symlink() or not path.is_file():
        raise ValueError("expected a local queue file")
    state = json.loads(path.read_bytes())
    if not isinstance(state, dict) or state.pop("checksum", None) != digest(state):
        raise ValueError("invalid queue file")
    if batch is not None and batch != state["batch"]:
        raise ValueError("wrong batch")
    return state


def update(path, *, batch=None, packets=None, action="status", receipt=None,
           report=None, reason=None, snapshot=None):
    """Serialize each mutation. Atomic replacement lets readers take a snapshot."""
    path = Path(path)
    if action == "status":
        return _read(path, batch)
    if action == "freeze":
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    elif not path.parent.is_dir():
        raise ValueError("missing queue")
    lock = path.with_name(path.name + ".lock")
    with os.fdopen(os.open(lock, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600), "r+") as stream:
        try:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("queue busy") from None
        state = None
        if action != "freeze" or path.exists() or path.is_symlink():
            state = _read(path, batch)
        if action == "freeze":
            # Keep even a slow recheck inside the same single-writer boundary.
            if callable(packets):
                packets = packets()
            state = _freeze(batch, packets, state)
            state["snapshot"] = snapshot
        else:
            _transition(state["items"], action, receipt, report, reason)
        _schedule(state)
        _save(path, state)
        return state
