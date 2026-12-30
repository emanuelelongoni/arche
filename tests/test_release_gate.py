"""Offline publication rehearsal. Keys and repositories are disposable."""
from datetime import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import release_gate as gate  # noqa: E402
import release_tree  # noqa: E402


@pytest.fixture
def rehearsal(tmp_path, monkeypatch):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(tmp_path), *args], text=True).strip()

    def commit(file, value):
        (tmp_path / file).write_text(value)
        git("add", file)
        git("-c", "user.name=Test", "-c", "user.email=t@example.org", "commit", "-qm", value)
        return git("rev-parse", "HEAD")

    git("init", "-q")
    (tmp_path / "web").mkdir()
    live = commit("web/home", "old")
    sha = commit("web/home", "reviewed")
    tree = git("rev-parse", "HEAD^{tree}")
    later = commit("web/other", "unapproved")
    monkeypatch.setattr(gate.astra, "ROOT", tmp_path)
    key = tmp_path / "sign"
    subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
    trust = tmp_path / "trusted"
    trust.write_text("arche-release " + key.with_suffix(".pub").read_text())
    plan = dict(repository="emanuelelongoni/arche", ref=gate.BRANCH, live=live, production=live,
                candidate=sha, approved_tree=tree, remove=[], timing="nightly", selection="web",
                feature=[live, sha], resolved={}, rome_minute="2026-12-30T22:00+0100")
    checks = dict(install=True, build=True, pages=True, candidate=sha, tree=tree, log_dry_run=True)
    now = datetime.fromisoformat("2026-12-30T21:00:15+00:00")

    def sign(approval="owner approval", early=None):
        for k, body in [("approval", approval), ("checks", json.dumps(checks)), ("early_request", early)]:
            if body is not None:
                (tmp_path / k).write_text(body)
                plan[k] = hashlib.sha256(body.encode()).hexdigest()
        data = json.dumps(plan).encode()
        (tmp_path / "receipt.json").write_bytes(data)
        signature = subprocess.check_output(["ssh-keygen", "-Y", "sign", "-q", "-f", key, "-n", gate.NAMESPACE],
                                             input=data)
        (tmp_path / "receipt.json.sig").write_bytes(signature)

    sign()
    return plan, checks, sign, (tmp_path, trust, live, sha, now), later


def test_only_the_selected_commit_even_if_main_moves(rehearsal):
    plan, _, _, args, later = rehearsal
    assert gate.verify(*args)["candidate"] == plan["candidate"]
    folder, trust, live, candidate, now = args
    for old, new in [(live, later), (later, candidate), (live, "0" * 40)]:
        with pytest.raises(ValueError):
            gate.verify(folder, trust, old, new, now)
    with pytest.raises(ValueError, match="minute"):
        gate.verify(*args[:-1], now.replace(minute=1))


@pytest.mark.parametrize("file", ["receipt.json", "approval", "checks"])
def test_changed_evidence(rehearsal, file):
    _, _, _, args, _ = rehearsal
    (args[0] / file).write_text("different")
    with pytest.raises((ValueError, subprocess.CalledProcessError)):
        gate.verify(*args)


@pytest.mark.parametrize("what", ["production", "tree", "pages", "remove", "feature", "parent"])
def test_signed_but_inconsistent(rehearsal, what):
    plan, checks, sign, args, later = rehearsal
    if what == "production":
        plan["production"] = later
    if what == "tree":
        plan["approved_tree"] = later
    if what == "pages":
        checks["pages"] = False
    if what == "remove":
        plan["remove"] = ["web/home"]
    if what == "feature":
        plan["feature"][1] = later
    if what == "parent":
        plan["candidate"] = later
        args = (*args[:3], later, args[-1])
    sign()
    with pytest.raises(ValueError):
        gate.verify(*args)


def test_rome_summer_and_explicit_early(rehearsal):
    plan, _, sign, args, _ = rehearsal
    now = datetime.fromisoformat("2027-06-01T20:00:00+00:00")
    plan["rome_minute"] = "2027-06-01T22:00+0200"
    sign()
    gate.verify(*args[:-1], now)
    plan["rome_minute"] = "2027-06-01T21:00+0200"
    early = now.replace(hour=19)
    sign()
    with pytest.raises(ValueError, match="22:00"):
        gate.verify(*args[:-1], early)
    plan["timing"] = "explicit"
    sign()
    with pytest.raises((KeyError, OSError)):
        gate.verify(*args[:-1], early)
    sign(early="Synthetic early release authorization")
    gate.verify(*args[:-1], early)


def test_desk_group(rehearsal):
    plan, _, sign, args, _ = rehearsal
    plan["selection"] = "desk"
    before, after = map(release_tree.listing, args[2:4])
    mark = release_tree.mark(release_tree.grouped(before, after, after)["site:web"])
    sign(f"- Site (`site:web` as of `{mark}`): automatic")
    gate.verify(*args)
    sign("- Site (`site:web` as of `0000000000`): automatic")
    with pytest.raises(ValueError, match="group"):
        gate.verify(*args)


def test_push_scope():
    regular = "HEAD a refs/heads/topic b"
    online = "HEAD a refs/heads/online b"
    assert gate.proposed([regular]) is None
    assert gate.proposed([online]) == ("b", "a")
    with pytest.raises(ValueError):
        gate.proposed([regular, online])


def test_hook_allows_topics_but_stops_unsigned_online(tmp_path):
    root = Path(__file__).resolve().parents[1]
    hook = root / ".githooks/pre-push"
    for ref, ok in [("topic", True), ("online", False)]:
        result = subprocess.run([hook], input=f"HEAD {'a'*40} refs/heads/{ref} {'b'*40}\n",
                                cwd=root, text=True, capture_output=True,
                                env={"HOME": str(tmp_path), "PATH": gate.os.environ["PATH"]})
        assert (result.returncode == 0) == ok
        if not ok:
            assert "ARCHE_RELEASE_RECEIPT" in result.stderr
