"""Public trace of the column calculation and separate horizontal construction."""
import json

import yaml
from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_horizontal_exercise_is_required_and_unsolved():
    record = read("A.xIX.9.10")
    assert record["assignment"] == "M058"
    prompt = record["occurrences"]["A.xIX.9.10"]
    assert prompt["role"] == "prompt" and prompt["pdf"] == [720, 720]
    assert prompt["printed"] == [697, 697] and prompt["y"] == 152.2
    body = record["atoms"]["x.mod.columns.grothendieck"]["body"]
    for dependency in ["projectives", "right-exact", "G-acyclic", "Cartan", "horizontal",
                       "IX.7.6", "IX.8.8", "LₚG", "Lₚ₊q"]:
        assert dependency in body
    for part in ["hypotheses", "resolutions", "filtration", "derived-comparison", "convergence",
                 "naturality", "abutment"]:
        assert f"M058/A.xIX.9.10/{part}/horizontal" in record["gaps"][part]
    report = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.xIX.9.10")
    assert report.returncode == 0, report.stderr + report.stdout
    task = json.loads(report.stdout)["detail"]["parts"]["grothendieck"]
    assert task["solutions"] == [] and task["status"] == "missing"


def test_column_reading_traces_the_definitions_and_does_not_claim_the_theorem():
    source = read("mod.columns.pages")
    assert source["assignment"] == "M058"
    assert source["passage"] == "A.p712-715"
    for label, page, y, part in [
        ("Definition 8.5", 690, 317.3, "double"),
        ("Definition 8.6", 691, 287.1, "double"),
        ("Vertical filtration", 713, 261.7, "cuts"),
        ("Induced filtration", 713, 558.7, "cuts"),
        ("Definition 9.3", 714, 311.7, "rule"),
        ("Remark 9.4", 714, 421.8, "rule"),
        ("Theorem 9.5", 714, 529.0, "cuts"),
    ]:
        row, = (r for r in source["occurrences"].values() if r.get("label") == label)
        assert row["role"] == "passage" and part in row["parts"]
        assert (row["pdf"][0], row["printed"][0], row["y"]) == (page, page - 23, y)
    assert "9.5" in source["gaps"]["convergence"]
    for task in ["pulse", "lamps"]:
        prompt = read("x.mod.columns." + task)
        key, = prompt["appearances"]
        assert prompt["occurrences"][key]["role"] == "original-practice"
        solution = read("x.mod.columns." + task + ".solution")
        key, = solution["appearances"]
        assert solution["occurrences"][key]["role"] == "independent-solution"


def needs(key):
    path = REPO / f"library/atoms/column-lift/{key}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(path.read_text())["requires"]}


def test_standalone_hints_and_proofs_preserve_both_routes():
    arithmetic = "grp.foundations.eg-residues-under-addition"
    for part in ["wire", "pages", "total", "match", "unique"]:
        assert needs("mod.columns." + part)[arithmetic] == "read"
    for task in ["pulse", "lamps"]:
        key = "x.mod.columns." + task
        assert needs(key)[arithmetic] == "read"
        for hint in ["hint1", "hint2"]:
            deps = needs(f"mod.columns.{task}-{hint}")
            assert deps[key] == "read" and deps[arithmetic] == "apply"
            assert not any(k.endswith((".proof", ".witness", ".solution")) for k in deps)
        assert needs(key + ".solution")["mod.columns.match.proof"] == "apply"
    assert "mod.columns.rule" not in needs("x.mod.columns.lamps")
    assert needs("x.mod.columns.pulse")["mod.columns.rule"] == "read"
    assert needs("mod.columns.pages.proof")["mod.columns.rule"] == "apply"
    direct = needs("mod.columns.total.proof")
    assert direct["mod.columns.wire.proof"] == "apply"
    assert "mod.columns.pages.proof" not in direct and "mod.columns.rule" not in direct
    for part in ["wire", "pages", "total", "match"]:
        deps = needs(f"mod.columns.{part}.proof")
        assert deps["mod.columns.controls"] == "read"
        assert deps["grp.cosets.quotient-group"] == "apply"
        assert deps[arithmetic] == "apply"
    verify = needs("mod.columns.match.proof")
    assert verify["mod.columns.pages.proof"] == verify["mod.columns.total.proof"] == "apply"


def test_identical_layers_do_not_require_the_failed_claim_or_the_central_series_proof():
    items = read("mod.columns.unique")["atoms"]
    claim, counter = "mod.columns.unique", "mod.columns.unique.witness"
    assert items[claim]["refuted_by"] == [counter]
    assert items[counter]["refutes"] == claim
    assert items[counter]["lean"]["declaration"] == "Arche.ColumnLift.ambiguity"
    for key in [counter, "x.mod.columns.lamps.solution"]:
        assert needs(key)["grp.carry.machines"] == "read"
        assert "grp.carry.chains.proof" not in needs(key)
        assert claim not in needs(key)


def test_printed_deadline_fails_at_the_incoming_arrow():
    record = read("A.xIX.9.9")
    prompt = record["occurrences"]["A.xIX.9.9"]
    assert prompt["role"] == "prompt" and prompt["pdf"] == [720, 720]
    assert prompt["printed"] == [697, 697] and prompt["y"] == 121.7
    assert "r > j + 1" in record["atoms"]["x.mod.columns.deadline"]["body"]
    shift = record["occurrences"]["A.p716-719.direction"]
    assert shift["pdf"] == [717, 717] and shift["y"] == 384.7
    assert "M058/A.xIX.9.9/stability/incoming" in record["gaps"]["incoming"]
    witness = record["atoms"]["mod.columns.early.witness"]
    assert witness["refutes"] == "mod.columns.early"
    assert witness["lean"]["declaration"] == "Arche.ColumnLift.early"
    for entry in ["x.mod.columns.deadline", "mod.columns.deadline-hint1",
                  "mod.columns.deadline-hint2", "mod.columns.early.witness",
                  "x.mod.columns.deadline.solution"]:
        assert "mod.columns.early" not in needs(entry)
    assert needs("mod.columns.early.witness")["mod.columns.pages.proof"] == "apply"


def test_every_assembly_has_a_solution_but_the_general_construction_stays_open():
    report = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.p712-715")
    assert report.returncode == 0, report.stderr + report.stdout
    result = json.loads(report.stdout)
    parts = result["detail"]["passage_maps"]["A.p712-715.column-lift"]["parts"]
    for task in ["pulse", "lamps"]:
        assert parts[task]["solutions"] == [f"x.mod.columns.{task}.solution"]
    for part, name in {"wire": "wire", "pages": "pages", "total": "cohomology",
                       "match": "compareLayers"}.items():
        check = result["formal"]["checks"][f"mod.columns.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/column-lift.lean"
        assert check["declaration"] == "Arche.ColumnLift." + name
    assert result["release"]["completed"] == 0
