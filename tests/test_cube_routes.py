"""Roman IV 6–8, as read through the public source and proof reports."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    report = run_tool(*args)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def needs(atom):
    record = REPO / f"library/atoms/cube-routes/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_cubic_is_our_task_and_roman_supplies_the_tower():
    entry = read("source.py", "x.fld.cube.missing")
    assert entry["assignment"] == "M045"
    assert entry["appearances"] == ["arche.cube.missing"]
    task = entry["occurrences"]["arche.cube.missing"]
    assert task["role"] == "original-practice" and "pdf" not in task
    passage = read("source.py", "fld.cube.recover")
    tower = passage["occurrences"]["F.cube.tower"]
    assert (tower["pdf"], tower["printed"], tower["y"]) == ([148, 148], [152, 152], 103.9)
    assert "recover" in tower["parts"]
    assert needs("fld.cube.least.proof")["fld.choices.cube-test"] == "apply"
    assert needs("x.fld.cube.missing.solution")["fld.cube.least"] == "apply"
    assert "fld.choices.cube-test" not in needs("x.fld.cube.missing")
    assert "fld.cube.least" not in needs("fld.cube.missing-hint2")


def test_distinguish_an_injection_from_realising_every_permutation():
    reading = read("source.py", "fld.cube.all")
    general = reading["occurrences"]["F.cube.test"]
    assert (general["pdf"], general["printed"], general["y"]) == ([149, 149], [153, 153], 205.5)
    assert "fld.cube.degrees" not in needs("x.fld.cube.moves")
    assert "fld.cube.all" not in needs("fld.cube.moves-hint1")
    assert needs("fld.cube.moves-hint2")["fld.tower.degree"] == "apply"
    assert needs("fld.cube.degrees.proof")["fld.choices.cube-test"] == "apply"
    assert needs("fld.cube.all.proof")["fld.cube.faithful"] == "apply"
    assert needs("fld.cube.all.proof")["fld.cube.degrees"] == "apply"
    assert needs("x.fld.cube.moves.solution")["fld.cube.home"] == "apply"


def test_recover_the_fixer_without_assuming_the_result_of_the_exchange():
    reading = read("source.py", "fld.cube.boundary")
    general = reading["occurrences"]["F.cube.goal"]
    assert (general["pdf"], general["printed"], general["y"]) == ([165, 165], [170, 170], 514.1)
    assert needs("fld.cube.translations.proof")["fld.fixing.generator"] == "apply"
    assert needs("fld.cube.middle.proof")["fld.fixing.degree-index"] == "apply"
    assert needs("fld.cube.middle.proof")["grp.cosets.normality-at-index-two"] == "apply"
    assert needs("fld.cube.series.proof")["grp.cosets.prime-order-cyclic"] == "apply"
    assert "fld.cube.boundary" not in needs("fld.cube.series.proof")
    for item in ["x.fld.cube.exchange", "fld.cube.exchange-hint2", "fld.cube.swap"]:
        assert "fld.cube.series" not in needs(item)
    assert needs("fld.cube.swap.proof")["fld.cube.all"] == "apply"
    assert needs("x.fld.cube.exchange.solution")["fld.cube.swap"] == "apply"


def test_the_public_record_keeps_each_proof_and_each_worked_answer_visible():
    report = read("work.py", "coverage", "--edition", "F", "--passage", "F.p147-150",
                  "--unit", "F.p147-150")
    formal = report["formal"]
    for part, name in [
        ("roots", "roots"), ("recover", "recover"), ("least", "firstTrip"),
        ("home", "onlyIdentity"), ("action", "compose"), ("faithful", "faithful"),
        ("degrees", "degrees"), ("all", "allSix"), ("translations", "translations"),
        ("middle", "middle"), ("series", "series"), ("swap", "practice"),
    ]:
        entry = formal["checks"][f"fld.cube.{part}.proof"]
        assert entry["declaration"] == "Arche.CubeRoutes." + name
        assert entry["test"] == "tests/cube_routes.lean"
        assert entry["status"] == "scope-limited"
    mapped = report["detail"]["passage_maps"]["F.p147-150.cube"]["parts"]
    for part in ["missing", "moves", "chain", "exchange"]:
        assert mapped[part]["solutions"] == [f"x.fld.cube.{part}.solution"]
    assert report["release"]["completed"] == 0


def test_the_agreement_rule_handles_any_generating_set_and_refinement_has_its_terms():
    for part in ["home.proof", "faithful.proof", "moves-hint1", "exchange-hint2"]:
        assert needs("fld.cube." + part)["fld.cube.agreement"] == "apply"
    for part in ["series", "commute", "boundary"]:
        assert needs("fld.cube." + part)["grp.foundations.cyclic-group"] == "read"
    assert needs("fld.cube.boundary")["grp.series.refinement"] == "read"
    assert needs("fld.cube.boundary")["grp.cosets.quotient-group"] == "read"
    rule = read("source.py", "fld.cube.agreement")
    assert set(rule["appearances"]) == {"arche.cube.moves.answer", "arche.cube.exchange.answer"}
