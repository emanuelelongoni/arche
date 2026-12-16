"""One-point extensions, the printed criterion and the cross-block repair."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(key):
    path, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(path.read_text())


def needs(key):
    return {link["atom"]: link["capability"] for link in atom(key)["requires"]}


def test_read_the_definition_the_printed_test_and_its_repair_separately():
    source = read("B.p094-097.infinity")
    assert source["assignment"] == "M064"
    assert source["passage"] == "B.p094-097"
    positions = source["occurrences"]
    definition = positions["B.p094-097.infinity"]
    assert definition["pdf"] == [97, 97] and definition["printed"] == [98, 98]
    assert definition["y"] == 424.7
    printed = positions["B.p098-101.criterion"]
    assert printed["pdf"] == [98, 98] and printed["printed"] == [99, 99]
    assert printed["y"] == 73.1
    assert positions["B.p098-101.converse"]["y"] == 202.6
    assert positions["arche.infinity.repair"]["role"] == "suggested-correction"
    assert "B.p098-101.criterion" in read("top.infinity.printed")["appearances"]
    assert atom("top.infinity.printed.witness")["refutes"] == "top.infinity.printed"
    assert atom("top.infinity.criterion.proof")["proves"] == "top.infinity.criterion"
    assert "top.infinity.printed" not in needs("top.infinity.criterion.proof")


def test_public_tasks_and_both_hints_have_their_own_way_in():
    for part, background in (("build", "top.infinity.target"),
                             ("travel", "top.infinity.tail"),
                             ("lamps", "top.limits.continuity")):
        task = f"x.top.infinity.{part}"
        for key in (task, f"top.infinity.{part}-hint1", f"top.infinity.{part}-hint2"):
            uses = needs(key)
            assert background in uses
            assert not any(k.endswith((".proof", ".solution", ".witness")) for k in uses)
        solution = task + ".solution"
        assert atom(solution)["solves"] == task and background in needs(solution)
    assert needs("top.infinity.forced.proof")["top.sep.cut"] == "apply"
    assert needs("top.infinity.recover.proof")["top.infinity.forced.proof"] == "apply"
    assert needs("top.infinity.valid.proof")["top.sep.cut"] == "apply"
    assert needs("top.infinity.separate.proof")["top.infinity.around.proof"] == "apply"
    assert needs("top.infinity.escape.proof")["top.infinity.around.proof"] == "apply"
    assert needs("top.infinity.collision.proof")["top.infinity.escape.proof"] == "apply"
    assert needs("top.infinity.panel.proof")["top.windows.valid.proof"] == "apply"
    assert atom("top.infinity.restless.witness")["refutes"] == "top.infinity.restless"
    assert needs("x.top.infinity.lamps.solution")["top.infinity.restless.witness"] == "apply"
    for key in ("escape", "collision", "old-limits", "dark", "stays"):
        assert "top.infinity.tail" in needs(f"top.infinity.{key}")
        assert "top.infinity.tail" in needs(f"top.infinity.{key}.proof")


def test_general_neighbourhoods_and_the_discrete_case_use_only_their_own_facts():
    for key in ("ordinary", "around"):
        for ending in ("", ".proof"):
            assert "top.family.compact" in needs(f"top.infinity.{key}{ending}")
            assert "top.infinity.model" in needs(f"top.infinity.{key}{ending}")
    assert "top.sep.closed" not in needs("top.infinity.ordinary.proof")
    assert needs("top.infinity.around.proof")["top.sep.closed"] == "apply"
    assert needs("top.infinity.dark.proof")["top.infinity.singletons.proof"] == "apply"
    assert "top.infinity.discrete.proof" not in needs("top.infinity.dark.proof")
    assert "top.infinity.bijection" not in needs("top.infinity.finite.proof")
    assert needs("top.infinity.unique.proof")["top.infinity.bijection"] == "apply"


def test_public_imports_and_continuation_across_the_page_break():
    def block(key):
        result = run_tool("work.py", "coverage", "--edition", "B", "--passage", key, "--unit", key)
        assert result.returncode == 0, result.stderr + result.stdout
        return json.loads(result.stdout)

    report = block("B.p094-097")
    detail = report["detail"]["passage_maps"]["B.p094-097.infinity"]
    for part in ("build", "travel", "lamps"):
        assert detail["parts"][part]["solutions"] == [f"x.top.infinity.{part}.solution"]
    for part, declaration in (
        ("forced", "forced"), ("recover", "recover"), ("valid", "extension"),
        ("copy", "copy"), ("ordinary", "ordinary"), ("around", "around"),
        ("cover", "cover"), ("separate", "separate"), ("density", "density"),
        ("criterion", "criterion"), ("unique", "uniqueOver"), ("old-limits", "oldLimits"),
        ("escape", "escape"), ("collision", "collision"), ("finite", "finiteTest"),
        ("singletons", "singletons"), ("discrete", "discreteSpace"), ("stays", "stays"),
        ("dark", "dark"), ("beyond", "beyond"), ("moving", "moving"), ("panel", "switchboard")
    ):
        check = report["formal"]["checks"][f"top.infinity.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == f"Arche.Infinity.{declaration}"
        assert check["test"] == "tests/infinity.lean"
        assert check["scope"] == atom(f"top.infinity.{part}.proof")["lean"]["scope"]
    continuation = block("B.p098-101")["detail"]["backlinks"]["B.p094-097.infinity"]
    assert continuation["owner"] == "B.p094-097"
    assert "B.p098-101.criterion" in continuation["occurrences"]
