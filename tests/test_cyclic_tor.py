"""Public trace from the missing inputs back to the chosen resolution."""
import json

import yaml
from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_sidedness_and_the_resolution_without_claiming_exercise_2_15():
    result = read("mod.tor.recover")
    assert result["assignment"] == "M056"
    assert result["passage"] == "A.p531-534"
    for label, page, y, part in [
        ("Sides", 523, 575.9, "tensor"), ("Definition 2.1", 524, 286.2, "tensor"),
        ("Example 2.2", 525, 185.8, "calibrate"), ("Example 2.11", 530, 259.4, "preserve"),
        ("Free resolution recipe", 532, 329.9, "recipe"),
        ("Projective resolutions", 571, 373.8, "resolution"),
        ("Recall of Tor", 575, 470.2, "recipe"),
    ]:
        row, = (r for r in result["occurrences"].values() if r.get("label") == label)
        assert row["role"] == "passage" and part in row["parts"]
        assert (row["pdf"][0], row["printed"][0], row["y"]) == (page, page - 23, y)
    assert "A.xVIII.2.15" in result["gaps"]["survey"]
    assert {row["role"] for row in result["occurrences"].values()} == {
        "passage", "original-practice", "independent-solution"}
    for task in ["echo", "swap"]:
        prompt = read("x.mod.tor." + task)
        key, = prompt["appearances"]
        assert prompt["occurrences"][key]["role"] == "original-practice"
        solution = read("x.mod.tor." + task + ".solution")
        key, = solution["appearances"]
        assert solution["occurrences"][key]["role"] == "independent-solution"


def needs(key):
    path = REPO / f"library/atoms/cyclic-tor/{key}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(path.read_text())["requires"]}


def test_reading_a_statement_or_attempting_a_task_never_requires_the_derivation():
    for part in ["calibrate", "trace", "row", "spacing", "recover", "cyclic", "preserve"]:
        inputs = needs("mod.tor." + part)
        assert inputs["mod.balance.linear"] == "read"
        assert inputs["grp.foundations.eg-residues-under-addition"] == "read"
        assert not any(key.endswith((".proof", ".solution", ".witness")) for key in inputs)
    assert needs("mod.tor.trace")["mod.tor.calibrate"] == "read"
    for task in ["echo", "swap"]:
        key = "x.mod.tor." + task
        for consumer in [key, "mod.tor." + task + "-hint1", "mod.tor." + task + "-hint2"]:
            inputs = needs(consumer)
            assert not any(k.endswith((".proof", ".witness", ".solution")) for k in inputs)
            if consumer == key:
                for k in ["mod.tor.tensor", "mod.tor.resolution", "mod.tor.recipe",
                          "mod.balance.homology", "mod.balance.exact"]:
                    assert inputs[k] == "read"
            else:
                assert inputs[key] == "read"
                assert inputs["grp.foundations.eg-residues-under-addition"] == "apply"


def test_recovering_cycles_and_numbering_them_can_be_studied_separately():
    inputs = needs("mod.tor.recover.proof")
    for k in ["mod.tor.row.proof", "mod.tor.trace.proof", "mod.balance.homology",
              "mod.tor.recipe", "mod.tor.resolution", "mod.tor.tensor"]:
        assert inputs[k] == "apply"
    assert "mod.tor.spacing.proof" not in inputs
    spacing = needs("mod.tor.spacing.proof")
    assert spacing["grp.homs.injective-iff-trivial-kernel"] == "apply"
    assert all(not k.startswith("mod.tor.") for k in spacing)
    assert needs("mod.tor.row.proof")["mod.balance.exact"] == "apply"
    assert needs("mod.tor.calibrate.proof")["mod.tor.tensor"] == "apply"
    assert needs("mod.tor.trace.proof")["mod.tor.calibrate.proof"] == "apply"
    assert needs("mod.tor.preserve.witness")["mod.tor.trace.proof"] == "apply"
    for task in ["echo", "swap"]:
        inputs = needs("x.mod.tor." + task + ".solution")
        for k in ["mod.tor.row.proof", "mod.tor.trace.proof", "mod.tor.recover.proof",
                  "mod.balance.homology", "mod.balance.exact", "grp.factors.linear"]:
            assert inputs[k] == "apply"
        if task == "echo":
            assert inputs["mod.tor.preserve.witness"] == "apply"
            assert "mod.tor.spacing.proof" not in inputs
        else:
            assert inputs["mod.tor.spacing.proof"] == "apply"
            assert inputs["mod.tor.cyclic.proof"] == "apply"


def test_public_coverage_keeps_both_tasks_and_the_first_variable_derivation():
    report = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.p531-534")
    assert report.returncode == 0, report.stderr + report.stdout
    result = json.loads(report.stdout)
    parts = result["detail"]["passage_maps"]["A.p531-534.cyclic-tor"]["parts"]
    for task in ["echo", "swap"]:
        assert parts[task]["solutions"] == ["x.mod.tor." + task + ".solution"]
    for part in ["calibrate", "trace", "row", "recover", "spacing", "cyclic"]:
        check = result["formal"]["checks"]["mod.tor." + part + ".proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/cyclic-tor.lean"
        assert check["declaration"] == "Arche.CyclicTor." + part
    assert result["release"]["completed"] == 0
