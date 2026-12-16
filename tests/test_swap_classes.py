"""M051 at the public catalogue and source boundaries."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def needs(key):
    record = REPO / f"library/atoms/swap-classes/{key}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_first_pile_needs_no_cosets_and_the_direct_proof_needs_no_actions():
    slips = read("source.py", "x.grp.slips.sort")
    assert slips["assignment"] == "M051"
    assert slips["appearances"] == ["arche.slips.sort"]
    assert "grp.cosets.coset" not in needs("x.grp.slips.sort")
    assert "grp.actions.orbit-stabiliser-bijection" not in needs("x.grp.slips.count")
    direct = needs("grp.slips.size.proof-cosets")
    assert "grp.actions.orbit-stabiliser-bijection" not in direct
    assert direct["grp.cosets.coset-equality"] == "apply"
    orbit = needs("grp.slips.size.proof-action")
    assert "grp.cosets.coset-equality" not in orbit
    assert orbit["grp.actions.orbit-stabiliser-bijection"] == "apply"


def test_restriction_changes_the_actor_without_giving_away_the_counterexample():
    result = read("source.py", "x.grp.slips.pin")
    assert result["appearances"] == ["arche.slips.pin"]
    prompt = result["atoms"]["x.grp.slips.pin"]["body"]
    assert "g·a=gag⁻¹" in prompt.replace(" ", "")
    assert "g ∈ H" in prompt and "g ∈ S₃" in prompt
    assert "grp.slips.piles" not in needs("x.grp.slips.pin")
    assert "grp.slips.lost.witness" not in needs("x.grp.slips.pin")
    assert "grp.slips.size" not in needs("x.grp.slips.pin")
    assert needs("x.grp.slips.pin.solution")["grp.slips.lost.witness"] == "apply"
    assert needs("grp.slips.lost.witness")["grp.slips.piles"] == "apply"


def test_the_return_defines_the_pile_without_showing_its_members():
    result = read("source.py", "x.grp.slips.job")
    prompt = result["atoms"]["x.grp.slips.job"]["body"]
    assert "gtg⁻¹" in prompt.replace(" ", "")
    assert "pile" in prompt and "same output" in prompt and "label e" in prompt
    assert "grp.slips.piles" not in needs("x.grp.slips.job")
    assert needs("x.grp.slips.job.solution")["grp.slips.piles"] == "apply"


def test_example_110_is_an_inline_demand_and_preserves_the_printed_boundary():
    result = read("source.py", "x.grp.slips.equation")
    assert result["appearances"] == ["A.p214-217.q02"]
    prompt = result["occurrences"]["A.p214-217.q02"]
    assert prompt["role"] == "prompt" and prompt["section"] == "IV.1.3"
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([214, 214], [191, 191], 287.3)
    solution = read("source.py", "x.grp.slips.equation.solution")
    assert solution["appearances"] == ["arche.slips.return"]
    assert needs("grp.slips.equation.proof")["grp.actions.orbits-partition"] == "apply"
    assert "grp.slips.lost.witness" not in needs("x.grp.slips.equation")


def test_new_labels_and_the_target_set_are_explained_at_direct_entry():
    assert needs("x.grp.slips.pin")["grp.actions.action"] == "read"
    assert needs("x.grp.slips.pin")["grp.foundations.subgroup-conventions"] == "read"
    assert needs("x.grp.slips.equation")["grp.slips.key"] == "read"
    assert needs("grp.slips.size.proof-action")["grp.cosets.index"] == "read"


def test_coverage_keeps_both_proof_routes_and_the_two_returns_separate():
    for block, group, unit, tasks, checks in (
        ("A.p210-213", "passage_maps", "A.p210-213.printer", ["sort", "count", "pin"],
         {"piles.proof": "piles", "size.proof-action": "byAction", "size.proof-cosets": "byCosets"}),
        ("A.p214-217", "informal", "A.p214-217.q02", ["equation", "job"],
         {"equation.proof": "equation"}),
    ):
        report = read("work.py", "coverage", "--edition", "A", "--passage", block, "--unit", block)
        parts = report["detail"][group][unit]["parts"]
        for part in tasks:
            assert parts[part]["solutions"] == [f"x.grp.slips.{part}.solution"]
        for proof, declaration in checks.items():
            entry = report["formal"]["checks"]["grp.slips." + proof]
            assert entry["declaration"] == "Arche.SwapClasses." + declaration
            assert entry["test"] == "tests/swap_classes.lean"
            assert entry["status"] == "scope-limited"
        assert report["release"]["completed"] == 0
