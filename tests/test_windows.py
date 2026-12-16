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
