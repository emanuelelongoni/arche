"""Public catalogue routes for local connectedness, including cold entry."""

import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(key):
    record, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(record.read_text())


def needs(key):
    return {link["atom"]: link["capability"] for link in atom(key)["requires"]}


def test_book_local_definitions_and_open_subspace_extension_are_distinct():
    source = read("B.p043-046.windows")
    assert source["assignment"] == "M061"
    assert source["passage"] == "B.p043-046"
    item = source["occurrences"]["B.p043-046.windows"]
    assert item["role"] == "passage" and item["label"] == "Definition 2.3"
    assert item["pdf"] == item["printed"] == [46, 46]
    assert item["y"] == 89.0
    assert "B.p043-046.windows" in read("top.windows.local")["appearances"]
    assert "B.p043-046.path-agreement" in read("top.windows.book")["appearances"]
    assert "B.p043-046.path-agreement" not in read("top.windows.agree")["appearances"]
    assert needs("top.windows.book.proof")["top.windows.agree.proof"] == "apply"


def test_read_a_task_its_hints_and_solution_without_an_earlier_attempt():
    for part, background in (("window", "top.windows.local"),
                             ("switch", "top.windows.lamps"),
                             ("paths", "top.windows.local-path")):
        task = f"x.top.windows.{part}"
        for key in (task, f"top.windows.{part}-hint1", f"top.windows.{part}-hint2"):
            uses = needs(key)
            assert background in uses
            assert not any(k.endswith((".proof", ".solution", ".witness")) for k in uses)
        solution = task + ".solution"
        assert atom(solution)["solves"] == task and background in needs(solution)
    assert needs("top.windows.criterion.proof")["top.windows.components"] == "apply"
    assert needs("top.windows.criterion.proof")["top.limits.continuity"] == "apply"
    assert needs("top.windows.agree.proof")["top.trace.forward.proof"] == "apply"
    assert needs("top.windows.agree.proof")["top.windows.path-test.proof"] == "apply"
    assert "top.windows.local-path" not in needs("top.windows.criterion.proof")
    assert needs("x.top.windows.switch.solution")["top.windows.global.witness"] == "apply"
    assert needs("x.top.windows.switch.solution")["top.windows.reverse.witness"] == "apply"


def test_the_new_window_questions_preserve_the_sine_curve_backlink():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p043-046",
                      "--unit", "B.p043-046")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    assert report["detail"]["backlinks"]["B.p039-042.trace"]["owner"] == "B.p039-042"
    detail = report["detail"]["passage_maps"]["B.p043-046.windows"]
    for part in ("window", "switch", "paths"):
        assert detail["parts"][part]["solutions"] == [f"x.top.windows.{part}.solution"]


def test_public_import_results_cover_the_window_proofs():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p043-046")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    for part, declaration in (
        ("basis", "basis"), ("criterion", "criterion"), ("whole", "whole"),
        ("path-basis", "pathBasis"), ("path-test", "pathTest"), ("forget", "forget"),
        ("agree", "agree"), ("book", "book"), ("journeys", "journeys"),
        ("valid", "board"), ("single", "single")
    ):
        check = report["formal"]["checks"][f"top.windows.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == f"Arche.Windows.{declaration}"
        assert check["test"] == "tests/windows.lean"


def test_continuation_keeps_the_same_owner_when_it_gains_its_own_map(tmp_path):
    """Use a disposable public report, first with just the earlier passage."""
    import shutil
    import subprocess
    import sys

    for folder in ("tools", "schema", "commission", "library/clusters",
                   "library/atoms/top-trace", "library/atoms/top-windows"):
        shutil.copytree(REPO / folder, tmp_path / folder)
    for path in ("library/sources/B.p039-042.trace.json", "library/migration/crosswalk.json",
                 "library/migration/target-status.json"):
        (tmp_path / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / path, tmp_path / path)

    def report(*options):
        return json.loads(subprocess.check_output(
            [sys.executable, "tools/work.py", "coverage", "--edition", "B", *options], cwd=tmp_path))

    first, next_block = "B.p039-042", "B.p043-046"
    earlier, later = first + ".trace", next_block + ".windows"
    focus = ("--passage", next_block, "--unit", next_block)
    original = report(*focus)
    old_link = original["detail"]["backlinks"][earlier]
    assert old_link == {"owner": first, "occurrences": [next_block + ".sine", next_block + ".waves"]}
    assert original["practice"]["of"] == original["mathematics"]["atoms"]["of"] == 0
    before = report("--passage", first)

    source = "library/sources/" + later + ".json"
    shutil.copy(REPO / source, tmp_path / source)
    current = report(*focus)
    assert current["detail"]["backlinks"][earlier] == old_link
    assert current["rows"][next_block]["backlinks"][earlier] == old_link
    assert current["practice"] == {"of": 3, "with_solution": 3, "missing": 0}
    assert current["mathematics"]["atoms"] == {"of": 45, "draft": 45}
    assert current["formal"]["proofs"]["of"] == 11
    task = report(*focus, "--part", later + "/switch")["detail"]
    assert task["solutions"] == ["x.top.windows.switch.solution"]

    reverse = report("--passage", first, "--unit", first)
    assert reverse["detail"]["backlinks"][later] == {
        "owner": next_block, "occurrences": [first + ".component", first + ".path-component"]}
    for field in ("practice", "mathematics", "formal"):
        assert reverse[field] == before[field]
    book = report("--unit", next_block)
    assert book["detail"]["backlinks"][earlier] == old_link
    assert book["rows"][first]["backlinks"][later]["owner"] == next_block
    assert book["source"]["starts"]["of"] == 82
    assert book["practice"]["of"] == before["practice"]["of"] + 3
    assert book["mathematics"]["atoms"]["of"] == before["mathematics"]["atoms"]["of"] + 45
