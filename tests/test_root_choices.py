"""The source reader distinguishes Roman's theorem from its two test fields."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_simple_step_crosses_the_page_and_keeps_the_ring_law_supplement_separate():
    report = read("F.p065-068.choices")
    assert report["assignment"] == "M043"
    theorem = report["occurrences"]["F.p065-068.unique"]
    assert theorem["pdf"] == [66, 67]
    assert theorem["printed"] == [68, 69]
    assert report["occurrences"]["F.p065-068.rule"]["y"] == 399.7
    assert "F.p065-068.unique" in read("fld.choices.unique")["appearances"]
    assert read("fld.choices.product.proof")["appearances"] == ["arche.choices.extension"]
    assert report["successors"]["count.proof"] == "fld.choices.count.proof"


def test_repeated_root_is_our_witness_and_keeps_the_counting_question_intact():
    report = read("fld.choices.shortcut.witness")
    assert report["appearances"] == ["arche.choices.square.answer"]
    assert report["atoms"]["fld.choices.shortcut"]["kind"] == "refuted-claim"
    assert report["occurrences"]["F.p081-083.pure"]["pdf"] == [82, 82]
    for key in ["cube", "maps", "square", "return"]:
        prompt = read(f"x.fld.choices.{key}")
        assert prompt["occurrences"][f"arche.choices.{key}"]["role"] == "original-practice"
        answer = "arche.choices.extension" if key == "maps" else f"arche.choices.{key}.answer"
        assert read(f"x.fld.choices.{key}.solution")["appearances"] == [answer]
        assert report["occurrences"][answer]["role"] == "independent-solution"


def test_a_scoped_import_for_every_simple_step_proof_and_no_inferred_witness_approval():
    result = run_tool("work.py", "coverage", "--edition", "F", "--passage", "F.p065-068")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    checks = report["formal"]["checks"]
    for part, declaration in [
        ("forced", "forced"), ("remainder", "longWord"), ("product", "product"),
        ("unique", "extendUniquely"), ("count", "count"), ("split", "splitCount"),
        ("closed", "closedCount"), ("cube-test", "threeTargets"), ("no-square", "noSquare")
    ]:
        proof = checks[f"fld.choices.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.RootChoices.{declaration}"
        test = "root_choices_unique" if part == "unique" else "root_choices"
        assert proof["test"] == f"tests/{test}.lean"
    assert "fld.choices.shortcut.witness" not in checks
    assert report["practice"] == {"of": 4, "with_solution": 4, "missing": 0}
    assert report["release"]["completed"] == 0


def test_a_square_prediction_can_be_made_before_the_verdict_or_any_transfer():
    def needs(key):
        path = REPO / f"library/atoms/root-choices/{key}.yaml"
        return {r["atom"] for r in yaml.safe_load(path.read_text())["requires"]}

    assert needs("x.fld.choices.square") == {
        "fld.choices.fractions", "fld.tower.degree-notation", "fld.choices.normal"}
    assert "fld.choices.normal" not in needs("fld.choices.binomial")
    assert "fld.choices.shortcut.witness" in needs("x.fld.choices.square.solution")
    assert "fld.choices.cube-test" in needs("x.fld.choices.return.solution")


def prerequisites(key):
    pending, visited = [key], set()
    while pending:
        current = pending.pop()
        if current in visited:
            continue
        visited.add(current)
        path, = (REPO / "library/atoms").glob(f"*/{current}.yaml")
        atom = yaml.safe_load(path.read_text())
        pending.extend(edge["atom"] for edge in atom.get("requires", []))
    return visited - {key}


def test_the_necessary_image_test_uses_only_polynomial_and_embedding_laws():
    required = prerequisites("fld.choices.forced.proof")
    assert {"fld.choices.generator", "fld.choices.embedding", "ring.forced.map"} <= required
    assert required.isdisjoint({"fld.choices.rules", "fld.choices.powers", "lin.coords.basis"})
    assert {"fld.choices.rules", "lin.coords.basis"} <= prerequisites("fld.choices.remainder.proof")


def test_characteristic_two_square_law_can_be_read_before_the_choice_of_field():
    required = prerequisites("fld.choices.square-law")
    assert {"ring.divisors.ring", "ring.witt.field"} <= required
    assert required.isdisjoint({"fld.choices.fractions", "ring.forced.arithmetic", "fld.choices.splitting"})
    witness = prerequisites("fld.choices.shortcut.witness")
    assert {"fld.choices.fractions", "fld.choices.square-law"} <= witness
