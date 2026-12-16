"""Track the two coordinate conventions and separate original practice from Aluffi VI."""

import json
from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_integer_specialisation_without_claiming_all_elementary_operations():
    result = read("mod.present.transport")
    assert result["assignment"] == "M053"
    for part, page, y in [("bases", 342, 361.6), ("cokernel", 365, 467.7),
                          ("transport", 368, 396.9), ("reduce", 369, 91.2)]:
        row = next(r for r in result["occurrences"].values() if part in r["parts"])
        assert (row["pdf"][0], row["printed"][0], row["y"]) == (page, page - 23, y)
        assert row["role"] == "passage"
        assert result["successors"][part] == "mod.present." + part
    proof = read("mod.present.transport.proof")
    occurrence, = proof["appearances"]
    assert proof["occurrences"][occurrence]["role"] == "independent-solution"
    assert result["gaps"]


def test_each_original_exercise_has_its_own_solution_and_the_gear_witness_is_separate():
    for part in ["walk", "gear"]:
        problem = read("x.mod.present." + part)
        question, = problem["appearances"]
        assert problem["occurrences"][question]["role"] == "original-practice"
        solution = read("x.mod.present." + part + ".solution")
        answer, = solution["appearances"]
        assert solution["occurrences"][answer]["role"] == "independent-solution"
        assert "pdf" not in solution["occurrences"][answer]
    assert "rank.witness" in solution["occurrences"][answer]["parts"]
    result = run_tool("work.py", "coverage", "--edition", "A", "--unit", "A.p368-371")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["A.p368-371.presentation"]["parts"]
    for part in ["walk", "gear"]:
        assert parts[part]["solutions"] == ["x.mod.present." + part + ".solution"]


def test_direct_entry_keeps_the_rational_detour_out_of_the_walk():
    from conftest import REPO
    import yaml

    def needs(atom):
        record = REPO / f"library/atoms/presentation/{atom}.yaml"
        return {edge["atom"]: edge["capability"] for edge in yaml.safe_load(record.read_text())["requires"]}

    for tag in ["walk", "gear"]:
        prompt = needs("x.mod.present." + tag)
        assert prompt["mod.present.cokernel"] == "read"
        assert not any(key.endswith((".proof", ".witness", ".solution")) for key in prompt)
        assert ("mod.present.rational" in prompt) == (tag == "gear")
        for stage in ["1", "2"]:
            hint = needs("mod.present." + tag + "-hint" + stage)
            assert hint["x.mod.present." + tag] == "read"
        solution = needs("x.mod.present." + tag + ".solution")
        assert solution["mod.present.diagonal.proof"] == "apply"
        assert solution["grp.homs.first-isomorphism"] == "apply"
    direct = needs("mod.present.diagonal.proof")
    for capability in ["grp.factors.linear", "grp.homs.first-isomorphism",
                       "grp.foundations.eg-residues-under-addition", "mod.balance.linear"]:
        assert direct[capability] == "apply"
    colour = needs("mod.present.colours.proof")
    for key in ["grp.abelian.relation-matrix", "grp.abelian.invariant-factors",
                "mod.present.reduce.proof", "mod.present.transport.proof"]:
        assert colour[key] == "apply"
    assert "mod.present.rational" not in colour
    assert needs("mod.present.rank.witness")["mod.present.rational"] == "apply"


def test_public_imports_preserve_the_general_transport_and_the_specific_colour_rule():
    result = run_tool("work.py", "coverage", "--edition", "A", "--passage", "A.p368-371")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    for part in ["transport", "diagonal", "reduce", "colours"]:
        entry = report["formal"]["checks"]["mod.present." + part + ".proof"]
        assert entry["status"] == "scope-limited"
        assert entry["declaration"] == "Arche.Presentation." + part
        assert entry["test"] == "tests/presentation.lean"
    assert report["release"]["completed"] == 0
