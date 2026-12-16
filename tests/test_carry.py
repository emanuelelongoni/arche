"""What must a reader bring when entering one of the M089 drafts directly?"""
import yaml

from conftest import REPO


def entry(key):
    return yaml.safe_load((REPO / "library/atoms/carry" / (key + ".yaml")).read_text())


def needs(record):
    return {link["atom"]: link["capability"] for link in record["requires"] if link["reason"]}


def test_the_switches_and_repair_are_separate_intact_problems():
    for task, core in (("switch", "grp.carry.machines"), ("ten", "grp.carry.wheel")):
        key = "x.grp.carry." + task
        question, answer = entry(key), entry(key + ".solution")
        assert answer["solves"] == key
        for record in (question, answer):
            assert {core, "grp.extensions.section", "grp.extensions.split-extension",
                    "grp.carry.entry"} <= needs(record).keys()
            assert "grp.sections.change" not in needs(record)
        first, second = question["task"]["hints"]
        for hint in (first, second):
            assert core in needs(hint)
            assert needs(hint).keys() <= needs(question).keys()
        assert "grp.carry.entry" in needs(second)
        if task == "switch":
            assert "grp.nilpotent.central-series-definition" in needs(first)
        else:
            assert "grp.carry.machines" not in needs(question)


def test_separate_statements_and_proofs_at_their_point_of_use():
    for name, inputs in {
        "chains": {"grp.extensions.central-extension", "grp.nilpotent.central-series-definition",
                   "grp.nilpotent.nilpotent-group"},
        "tables": {"grp.extensions.section", "grp.carry.entry"},
        "contrast": {"grp.extensions.section", "grp.extensions.split-extension"},
        "products": {"grp.homs.kinds-of-homomorphism", "grp.products.direct-product"},
        "change": {"grp.extensions.central-extension", "grp.extensions.section",
                   "grp.carry.entry", "grp.foundations.abelian-group"},
    }.items():
        key = "grp.carry." + name
        statement, proof = entry(key), entry(key + ".proof")
        assert proof["proves"] == key
        for record in (statement, proof):
            assert inputs <= needs(record).keys()
            if name != "change":
                assert "grp.carry.machines" in needs(record)
                assert "grp.sections.change" not in needs(record)
        if name == "change":
            assert needs(proof)["grp.sections.change"] == "apply"
            assert "grp.sections.change" not in needs(statement)


def test_the_two_failures_have_different_targets_and_different_witnesses():
    for key, target in (("obstruction", "grp.carry.central-splits"),
                        ("miss", "grp.extensions.false-nonzero-factor-set-means-nonsplit")):
        witness = entry("grp.carry." + key)
        assert witness["refutes"] == target
        assert needs(witness)["grp.extensions.split-extension"] == "read"
        assert witness["lean"]["declaration"] == "Arche.Carry." + key
