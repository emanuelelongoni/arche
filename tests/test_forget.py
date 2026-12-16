"""Visit a reading through Smith or through a new proof and keep their scopes separate."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_separate_the_monoid_example_from_the_group_witness():
    witness = read("cat.forget.full.witness")
    assert witness["assignment"] == "M024"
    assert witness["appearances"] == ["arche.forget.switch.answer"]
    occ = witness["occurrences"]
    assert occ["S.p270-273.tests"]["label"] == "Definition 109"
    assert occ["S.p270-273.monoids"]["pdf"] == [270, 270]
    assert occ["S.p270-273.converse"]["printed"] == [254, 254]
    assert read("cat.forget.ticket.solution")["appearances"] == ["arche.forget.ticket.answer"]


def test_follow_the_reset_into_the_repaired_comma_square_and_the_hom_arrow():
    assert read("cat.forget.diagram")["passage"] == "S.p274-277"
    square = read("cat.forget.square")
    occ = square["occurrences"]
    assert occ["S.p282-285.repair"]["pdf"] == [285, 285]
    assert occ["S.p282-285.repair"]["label"] == "Definition 119"
    assert read("cat.forget.marks.solution")["appearances"] == ["arche.forget.marks.answer"]
    assert read("cat.forget.level")["passage"] == "S.p290-293"
    post = read("cat.forget.post.proof")
    assert post["occurrences"]["S.p294-297.post"]["label"] == "Theorem 150"
    assert post["appearances"] == ["arche.forget.post"]


def test_find_the_other_role_of_press_in_smith():
    reading = read("cat.forget.roles")
    assert reading["appearances"] == ["S.p258-261.action"]
    action = reading["occurrences"]["S.p258-261.action"]
    assert action["label"] == "F13" and action["pdf"] == [259, 259]


def test_find_each_proof_import_and_the_four_solutions_with_survey_still_open():
    for unit, names, tasks in [
        ("S.p254-257", ["laws"], []),
        ("S.p266-269", ["conservative"], ["ticket"]),
        ("S.p270-273", ["faithful", "unit", "transport"], ["switch", "clock"]),
        ("S.p274-277", ["paths"], []),
        ("S.p286-289", ["marked", "routes"], ["marks"]),
        ("S.p294-297", ["post"], []),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "S", "--passage", unit,
                          "--unit", unit)
        assert result.returncode == 0, result.stderr + result.stdout
        data = json.loads(result.stdout)
        for name in names:
            record = data["formal"]["checks"][f"cat.forget.{name}.proof"]
            assert record["status"] == "scope-limited"
            assert record["test"] == "tests/forget.lean"
        for task in tasks:
            maps = data["detail"]["passage_maps"].values()
            assert any(row["parts"].get(task, {}).get("solutions") ==
                       [f"cat.forget.{task}.solution"] for row in maps)
        assert data["release"]["completed"] == 0


def atom(key):
    (path,) = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(path.read_text())


def needs(part):
    record = atom("cat.forget." + part)
    return {edge["atom"]: edge["capability"] for edge in record["requires"]}


def test_the_two_hom_set_tests_use_injectivity_and_surjectivity_at_fixed_ends():
    assert needs("tests")["cat.cancel.functions"] == "read"
    for part in ("faithful", "full"):
        assert needs(part)["cat.forget.tests"] == "read"
    assert "cat.forget.tests" not in needs("switch")


def test_bijectivity_supplies_preimages_at_each_consumer_without_later_algebra():
    definition = "cat.quotients.bijection"
    for part in ("ticket", "clock", "transport", "ticket.solution"):
        requirements = needs(part)
        assert requirements[definition] == ("apply" if part == "ticket.solution" else "read")
        assert "grp.homs.kinds-of-homomorphism" not in requirements
    hint = atom("cat.forget.ticket")["task"]["hints"][0]
    assert definition in hint["requires"]
    assert "grp.homs.kinds-of-homomorphism" not in hint["requires"]

    pending = {definition, "cat.cancel.functions"}
    seen = set()
    while pending:
        key = pending.pop()
        seen.add(key)
        record = atom(key)
        assert record["kind"] == "definition", key
        pending.update(edge["atom"] for edge in record["requires"] if edge["atom"] not in seen)
