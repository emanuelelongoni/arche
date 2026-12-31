"""One controller per checkout. A receipt correlates local state with GitHub, never grants ownership."""
import contextlib
import fcntl
import hashlib
import json
import os
import re
import sys
import tempfile

import astra


def directory():
    return astra.ROOT / "build/astra"


def desk(name):
    if not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z0-9_-]+", name):
        sys.exit("astra: unsafe assignment name")
    return directory() / f"{name}.json"


def intent():
    return directory() / ".taking.json"


def active():
    return directory() / ".active"


@contextlib.contextmanager
def locked():
    """Never unlink the lock file. The OS releases the lock even after a crash."""
    if directory().resolve() != astra.ROOT.resolve() / "build/astra":
        sys.exit("astra: build/astra must belong to this checkout.")
    directory().mkdir(parents=True, exist_ok=True)
    with (directory() / ".lock").open("a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit("astra: another controller is using this checkout")
        yield


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def decode(text):
    """Neither a local checkpoint nor a board record can have competing values."""
    def unique(items):
        if len(dict(items)) != len(items):
            raise ValueError("duplicate key")
        return dict(items)

    return json.loads(text, object_pairs_hook=unique)


def read(path):
    try:
        if path.is_symlink():
            raise ValueError("symbolic link")
        data = decode(path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            if path in (intent(), active()) and data.pop("_check", None) != digest(data):
                raise ValueError("damaged checkpoint")
            return data
    except (OSError, ValueError):
        pass
    sys.exit(f"astra: missing or damaged {path.name}. Keep this checkout and reconcile manually.")


def sync_directory():
    fd = os.open(directory(), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write(path, data):
    """A crash leaves the previous complete file or the new one, never torn JSON."""
    directory().mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=directory(), mode="w", delete=False) as out:
        if path in (intent(), active()):
            data = dict(data, _check=digest(data))
        json.dump(data, out)
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)
    sync_directory()


def verify(record):
    if read(intent()) != record:
        sys.exit("astra: local attempt changed. Reconcile manually.")


def change(record, **fields):
    verify(record)
    record = dict(record, **fields)
    write(intent(), record)
    return record


def clear(record):
    verify(record)
    intent().unlink()
    sync_directory()


def guard():
    if os.path.lexists(intent()):
        sys.exit("astra: unresolved local claim attempt. Check board --status and reconcile-claim before continuing.")


def marker():
    return read(active()) if os.path.lexists(active()) else None


def start(action, claim, *, work, before=None):
    """Called under locked(). Preserve the prior receipt across same-name returns and renewal."""
    guard()
    target = desk(claim["name"])
    previous = digest(read(target)) if os.path.lexists(target) else None
    if before is not None and previous != digest(before):
        sys.exit("astra: receipt changed before renewal. Reconcile manually.")
    record = dict(action=action, claim=claim.copy(), previous=previous, active=marker(), work=work, author=astra.NAME)
    write(intent(), record)
    return record


def commit(record, claim):
    """Finish locally, including a restart between either rename and removing the journal."""
    verify(record)
    target = desk(claim["name"])
    checkpoint = dict(name=claim["name"], digest=digest(claim), work=record["work"], author=record["author"])
    existing = digest(read(target)) if os.path.lexists(target) else None
    if existing not in (record["previous"], checkpoint["digest"]) or marker() not in (record["active"], checkpoint):
        sys.exit("astra: local receipt changed. Reconcile manually.")
    write(target, claim)
    write(active(), checkpoint)
    clear(record)
