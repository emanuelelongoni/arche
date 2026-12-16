"""A factor-set reader can trace the printed sign separately from the two new tasks."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_sign_and_the_two_original_practice_questions():
    source = read("grp.sections.differential")
    assert source["unit"] == "A.p680-683.sections"
    leaf = source["occurrences"]["A.p680-683.sections"]
    assert leaf["role"] == "passage" and leaf["section"] == "IX.7.6"
    assert leaf["pdf"] == [680, 680] and leaf["printed"] == [657, 657]
    assert leaf["y"] == 459.6
    for part in ("lifts", "right"):
        task = f"x.grp.sections.{part}"
        prompt = read(task)
        assert prompt["appearances"] == [f"arche.sections.{part}"]
        original = prompt["occurrences"][prompt["appearances"][0]]
        assert original["role"] == "original-practice" and "M079" in original["origin"]
        assert source["successors"][part + ".solution"] == task + ".solution"


def test_teaching_uses_the_action_on_the_abelian_kernel_without_assuming_classification():
    data = read("grp.sections.action.proof")
    assert data["appearances"] == ["arche.sections.move"]
    assert data["atoms"]["grp.sections.action"]["kind"] == "statement"
    assert "grp.extensions.factor-set" not in data["successors"].values()


def test_recover_the_two_bracketings_and_a_change_in_one_extension():
    data = read("grp.sections.change.proof")
    assert data["appearances"] == ["arche.sections.change"]
    assert data["successors"]["cocycle.proof"] == "grp.sections.cocycle.proof"
    assert data["atoms"]["grp.sections.cocycle.proof"]["kind"] == "proof"
    assert data["atoms"]["grp.sections.change"]["kind"] == "statement"
    assert data["atoms"]["grp.sections.sign.proof"]["kind"] == "proof"


def test_find_both_witnesses_without_replacing_the_general_claim():
    data = read("grp.sections.miss")
    assert data["atoms"]["grp.sections.miss"]["kind"] == "witness"
    assert data["appearances"] == ["arche.sections.lifts.answer"]
    assert read("grp.sections.swap.witness")["appearances"] == ["arche.sections.right.answer"]
    assert data["atoms"]["grp.sections.swap"]["kind"] == "refuted-claim"


def test_follow_the_return_from_the_abstract_action_into_the_actual_table():
    report = read("grp.sections.return")
    assert report["appearances"] == ["arche.sections.return"]
    assert report["successors"]["multiplier"] == "grp.sections.multiplier"
    assert report["successors"]["lifts.solution"] == "x.grp.sections.lifts.solution"


def test_published_imports_are_scoped_to_four_proofs_and_leave_the_passage_open():
    result = run_tool("work.py", "coverage", "--edition", "A", "--passage", "A.p680-683",
                      "--unit", "A.p680-683")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    for part, end in (("action", "laws"), ("cocycle", "cocycle"),
                      ("change", "change"), ("sign", "aluffi")):
        row = report["formal"]["checks"][f"grp.sections.{part}.proof"]
        assert row["status"] == "scope-limited"
        assert row["declaration"] == "Arche.Sections." + end
        assert row["test"] == "tests/sections.lean"
    assert report["release"]["completed"] == 0


def atom(key):
    return yaml.safe_load((REPO / "library/atoms/sections" / (key + ".yaml")).read_text())


def test_each_action_consumer_distinguishes_the_laws_from_the_automorphisms():
    for part, capability in (("action", "read"), ("action.proof", "apply"), ("differential", "read")):
        links = {e["atom"]: e for e in atom("grp.sections." + part)["requires"]}
        assert links["grp.actions.action"]["capability"] == capability
        assert links["grp.homs.automorphism-group"]["capability"] == "read"
        if part == "differential":
            assert not any(key.startswith("grp.extensions.") for key in links)
            assert all("kernel" not in e["reason"] for e in links.values())


def test_each_hint_draws_on_the_matching_problem_without_assuming_the_solution():
    for part, extra in (("lifts", "grp.extensions.section"), ("right", "grp.sections.differential")):
        parent = atom("x.grp.sections." + part)
        needs = {e["atom"]: e["capability"] for e in parent["requires"]}
        first, second = parent["task"]["hints"]
        core = {"grp.sections.room", "grp.foundations.eg-residues-under-addition"}
        for hint, expected in ((first, core), (second, core | {extra})):
            assert set(hint["requires"]) == set(hint["reasons"]) == expected <= needs.keys()
            assert all(hint["reasons"][key] for key in expected)
        assert all(needs[key] == "apply" for key in core)
        assert needs[extra] == ("read" if part == "lifts" else "apply")
