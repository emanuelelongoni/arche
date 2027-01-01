import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent.parent / "tools"))
from compare_release import compare, overlay  # noqa: E402


def test_feature_preserves_live_only_files_and_flags_wholesale_replacement():
    live = {"web/interactive": 1, "web/home": 2, "library/a": 3}
    feature = {"web/home": 4, "library/b": 5}
    expected = overlay(live, {"web/home": 2}, feature, {})
    assert expected == dict(live, **{"web/home": 4})
    assert not compare(live, expected, expected, True, set())["selection_mismatch"]
    bad = compare(live, feature, expected, True, set())
    assert bad["unexpected_deletions"] == ["library/a", "web/interactive"]
    assert bad["outside_web"] == ["library/a", "library/b"]
    assert bad["selection_mismatch"] == ["library/a", "library/b", "web/interactive"]


def test_exact_removal_and_modes():
    live = {"web/a": 1, "web/b": ("100644", "abc")}
    candidate = {"web/b": ("100755", "abc")}
    report = compare(live, candidate, {"web/b": live["web/b"]}, True, {"web/a", "web/c"})
    assert not report["unexpected_deletions"]
    assert report["unused_removals"] == ["web/c"]
    assert report["selection_mismatch"] == ["web/b"]


def test_resolution_cannot_expand_scope():
    with pytest.raises(ValueError):
        overlay({}, {}, {"web/a": 1}, {"web/b": "any"})


def test_release_commit_and_conflicting_feature(tmp_path, monkeypatch, capsys):
    import json
    import subprocess
    import compare_release as check

    def git(*args):
        return subprocess.check_output(["git", "-C", str(tmp_path), *args], text=True).strip()

    def commit(value):
        (tmp_path / "web/home").write_text(value)
        git("add", "web/home")
        git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", value)
        return git("rev-parse", "HEAD")

    git("init", "-q")
    (tmp_path / "web").mkdir()
    base, live, candidate = map(commit, ("original", "live", "resolved"))
    monkeypatch.setattr(check.astra, "ROOT", tmp_path)

    def run(parent, *options):
        monkeypatch.setattr(sys, "argv", ["compare", parent, candidate, "--feature", base, candidate, *options])
        code = check.main()
        return code, json.loads(capsys.readouterr().out)

    assert run(base)[1]["errors"]
    assert run(live)[0] == 1
    assert run(live, "--resolved", "web/home=" + git("rev-parse", candidate + ":web/home"))[0] == 0
