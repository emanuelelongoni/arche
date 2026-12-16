"""What can be read directly from the public M071 drafts?"""

import yaml

from conftest import REPO


def entry(key):
    return yaml.safe_load((REPO / "library/atoms/top-dyadic" / (key + ".yaml")).read_text())


def needs(record):
    return {link["atom"]: link["capability"] for link in record["requires"] if link["reason"]}


def test_shrink_full_closed_sets_without_a_metric_and_compare_marks():
    for name, background in [
        ("build", {"top.sep.regions", "top.dyadic.marks", "top.family.compact",
                   "top.sep.closed-set", "top.limits.continuity"}),
        ("between", {"top.dyadic.marks", "top.net.arithmetic"}),
    ]:
        key = "top.dyadic." + name
        statement, proof = entry(key), entry(key + ".proof")
        assert proof["proves"] == key
        for record in (statement, proof):
            assert background <= needs(record).keys()
            assert "top.base.metric" not in needs(record)
            assert "top.baire.complete" not in needs(record)
        if name == "build":
            assert needs(proof)["top.sep.normal.proof"] == "apply"
            assert needs(proof)["top.tube.choice"] == "apply"
        else:
            assert needs(proof)["top.dyadic.floor"] == "apply"
            assert "top.sep.regions" not in needs(proof)


def test_reading_does_not_require_a_first_admission_or_separation_axioms():
    for name in ("bounds", "ends", "low", "high", "continuous", "separator"):
        key = "top.dyadic." + name
        statement, proof = entry(key), entry(key + ".proof")
        assert proof["proves"] == key
        for record in (statement, proof):
            uses = needs(record)
            if name != "separator":
                assert "top.dyadic.reading" in uses
                assert "top.sep.regions" not in uses
        if name == "separator":
            assert "top.sep.regions" in needs(statement)
            assert "top.dyadic.reading" not in needs(statement)
            assert needs(proof)["top.dyadic.build.proof"] == "apply"
        if name in ("low", "high", "continuous"):
            assert "top.limits.continuity" in needs(statement)
            assert "top.limits.continuity" in needs(proof)
    assert needs(entry("top.dyadic.high.proof"))["top.dyadic.between.proof"] == "apply"
    assert "top.dyadic.between.proof" not in needs(entry("top.dyadic.low.proof"))
    assert needs(entry("top.dyadic.continuous.proof"))["top.dyadic.rays"] == "apply"


def test_solve_each_task_with_only_the_inputs_named_for_that_entry():
    for task, core in (("dial", "top.sep.regions"), ("line", "top.dyadic.line"),
                       ("reverse", "top.dyadic.rooms")):
        key = "x.top.dyadic." + task
        question, answer = entry(key), entry(key + ".solution")
        assert answer["solves"] == key
        for record in (question, answer, *question["task"]["hints"]):
            assert core in needs(record)
        for record in (question, *question["task"]["hints"]):
            assert not any(k.endswith((".proof", ".solution", ".witness")) for k in needs(record))
        if task != "dial":
            assert "top.dyadic.reading" in needs(question)
            assert "top.sep.regions" not in needs(answer)
    witness = entry("top.dyadic.reverse.witness")
    assert witness["refutes"] == "top.dyadic.reverse"
    assert needs(witness)["top.dyadic.backwards"] == "apply"
    assert needs(entry("x.top.dyadic.reverse.solution"))[witness["id"]] == "apply"


def test_detours_do_not_gate_each_other_or_the_example():
    for part in ("formula", "formula.proof", "reverse", "reverse.witness"):
        uses = needs(entry("top.dyadic." + part))
        assert {"top.dyadic.rooms", "top.dyadic.marks", "top.dyadic.reading",
                "top.family.line", "top.family.compact"} <= uses.keys()
        assert "top.baire.plan" not in uses and "cat.polarity.building" not in uses
    for part, local, other in [("keys", "cat.polarity.building", "top.baire.plan"),
                               ("balls", "top.baire.plan", "cat.polarity.building")]:
        uses = needs(entry("top.dyadic." + part))
        assert local in uses and other not in uses
