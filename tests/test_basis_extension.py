"""A passage crossing a scan boundary and its original continuations."""
import json

from conftest import run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_extension_theorem_keeps_the_two_clauses_and_prior_derivation():
    unit = "L.p093-096.extension"
    report = read("source.py", unit)
    assert report["edition"]["code"] == "L"
    assert report["edition"]["version"] == "2.2.0"
    assert report["assignment"] == "M030"
    theorem = report["occurrences"][unit]
    assert (theorem["pdf"], theorem["printed"], theorem["y"]) == ([96, 97], [84, 85], 669.7)
    assert {report["successors"][part] for part in theorem["parts"]} == {
        "lin.maps.extension", "lin.maps.agreement"}
    route = read("source.py", "lin.maps.extension.proof")
    assert route["appearances"] == ["L.p093-096.construction"]
    assert route["occurrences"][route["appearances"][0]]["order"] < theorem["order"]


def test_survey_and_coefficient_practice_are_original_and_do_not_consume_numbered_starts():
    for key, passage in (("survey", "L.p113-116"), ("coefficient", "L.p145-148")):
        task = f"x.lin.maps.{key}"
        source = read("source.py", task)
        assert source["passage"] == passage
        occurrence, = source["appearances"]
        prompt = source["occurrences"][occurrence]
        assert prompt["role"] == "original-practice" and "pdf" not in prompt
        block = read("work.py", "coverage", "--edition", "L", "--passage", passage, "--unit", passage)
        detail = block["detail"]["passage_maps"][source["unit"]]
        assert detail["parts"][key]["solutions"] == [task + ".solution"]
        assert block["release"]["completed"] == 0


def test_preserve_the_change_of_coordinates_step_as_a_reusable_argument():
    report = read("source.py", "lin.maps.directions.proof")
    assert report["appearances"] == ["arche.lin.directions"]
    assert report["atoms"]["lin.maps.directions"]["kind"] == "statement"
    assert report["occurrences"]["arche.lin.directions"]["role"] == "independent-solution"


def test_trace_consumer_can_find_the_two_basis_proofs_without_a_completion_claim():
    block = read("work.py", "coverage", "--edition", "L", "--passage", "L.p105-108",
                 "--unit", "L.p105-108")
    checks = block["formal"]["checks"]
    for proof, name in (("concatenate", "concatenate"), ("glue", "glue")):
        evidence = checks[f"lin.maps.{proof}.proof"]
        assert evidence["declaration"] == f"Arche.BasisExtension.{name}"
        assert evidence["status"] == "scope-limited"
    assert block["release"]["completed"] == 0


def test_survey_claim_identifies_the_map_before_the_chapter_three_terminology():
    source = read("source.py", "arche.lin.survey")
    claim = source["atoms"][source["successors"]["false"]]
    assert claim["kind"] == "refuted-claim"
    assert r"T\colon\mathbb Q^2\to\mathbb Q" in claim["body"]
    assert "functional" not in claim["body"]
