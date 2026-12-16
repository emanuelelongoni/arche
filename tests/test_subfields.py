"""Roman IV 11.1 keeps both given fields in one attempt."""

import json

import yaml
from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_one_numbered_start_and_no_answer_borrowed_from_the_next_exercise():
    record = read("x.fld.finite.count")
    assert record["unit"] == "F.x11.1" and record["passage"] == "F.p212-215"
    assert record["appearances"] == ["F.x11.1"]
    prompt = record["occurrences"]["F.x11.1"]
    assert prompt["role"] == "prompt" and prompt["label"] == "1"
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([213, 213], [220, 220], 210.9)
    assert prompt["parts"] == ["subfields"]
    task = record["atoms"]["x.fld.finite.count"]["body"]
    assert task.index("1024") < task.index("729")
    assert not any(o["role"] == "supplied-answer" for o in record["occurrences"].values())
    answer = read("x.fld.finite.count.solution")
    key, = answer["appearances"]
    assert answer["occurrences"][key]["role"] == "independent-solution"
    for sizes in ["2, 4, 32, 1024", "3, 9, 27, 729"]:
        assert sizes in answer["atoms"]["x.fld.finite.count.solution"]["body"]


def needs(key):
    atom = yaml.safe_load((REPO / f"library/atoms/finite-fields/{key}.yaml").read_text())
    return {edge["atom"]: edge["capability"] for edge in atom["requires"]}


def test_inclusion_detour_and_embedding_failure_are_separate_from_the_short_solution():
    record = read("fld.finite.count-maps")
    claim, counter = "fld.finite.count-maps", "fld.finite.count-maps.witness"
    assert record["atoms"][claim]["refuted_by"] == [counter]
    assert record["atoms"][counter]["refutes"] == claim
    assert record["atoms"][counter]["lean"]["declaration"] == "Arche.Subfields.duplicate"
    assert needs(counter)["fld.frobenius.finite"] == "apply"
    assert claim not in needs(counter)
    assert needs("fld.finite.count-detour")["fld.finite.inclusion.proof"] == "apply"
    route = needs("fld.finite.divisors.proof")
    for key in ["prime-base.proof", "quoted-embedding", "fixed-field", "inclusion"]:
        assert route["fld.finite." + key] == "apply"
    for key in ["fld.finite.divisors.proof", "x.fld.finite.count.solution"]:
        assert "fld.finite.inclusion.proof" not in needs(key)
        assert "fld.frobenius.finite" not in needs(key)
    assert needs("x.fld.finite.count.solution")["fld.finite.lists.proof"] == "apply"
    assert needs("fld.finite.count-hint2")["fld.tower.degree"] == "apply"


def test_prescribed_field_has_its_own_problem_and_a_counterexample_to_the_size_test():
    task = "x.fld.finite.over-four"
    practice = read(task)
    key, = practice["appearances"]
    assert practice["occurrences"][key]["role"] == "original-practice"
    for prompt in [task, "x.fld.finite.count"]:
        assert needs(prompt) == {"fld.tower.extension": "read"}
        for n in [1, 2]:
            hint = needs(prompt[2:] + "-hint" + str(n))
            assert hint[prompt] == "read"
            assert not any(key.endswith((".proof", ".witness", ".solution")) for key in hint)
    proof = "fld.finite.relative.proof"
    assert needs(proof)["fld.finite.inclusion"] == "apply"
    assert needs(task + ".solution")[proof] == "apply"
    assert needs(task + ".solution")["fld.finite.threshold.witness"] == "apply"
    threshold = read("fld.finite.threshold")
    witness = threshold["atoms"]["fld.finite.threshold.witness"]
    assert witness["refutes"] == "fld.finite.threshold"
    assert witness["lean"]["declaration"] == "Arche.Subfields.changeBase"
    for key in [proof, task + ".solution", "fld.finite.threshold.witness"]:
        assert "fld.finite.threshold" not in needs(key)


def test_pinned_public_import_keeps_the_numbered_start_distinct_from_the_transfer():
    report = run_tool("work.py", "coverage", "--edition", "F", "--passage", "F.p212-215",
                      "--unit", "F.x11.1")
    assert report.returncode == 0, report.stderr
    result = json.loads(report.stdout)
    assert result["release"]["completed"] == 0
    parts = result["detail"]["parts"]
    assert parts["subfields"]["solutions"] == ["x.fld.finite.count.solution"]
    assert parts["subfields"]["match_status"] == "matched"
    assert parts["subfields"]["step"]["id"] == "count"
    assert set(parts["subfields"]["matches"]) == {"F.x11.1"}
    assert parts["over-four"]["solutions"] == ["x.fld.finite.over-four.solution"]
    for proof, declaration in [("prime-base", "primeBase"), ("divisors", "classification"),
                               ("lists", "both"), ("relative", "changeBase")]:
        check = result["formal"]["checks"]["fld.finite." + proof + ".proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/subfields.lean"
        assert check["declaration"] == "Arche.Subfields." + declaration
