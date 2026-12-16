"""B 6.4 in the catalogue. Keep the exercise, theorem and hint distinct."""
import json

from conftest import run_tool


def read(*args):
    result = run_tool("source.py", *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_two_diagonals_belong_to_the_reconstruction():
    assert read("x.top.interchange.tiles")["appearances"] == ["arche.interchange.blanks"]
    assert read("top.interchange.laws.proof")["appearances"] == ["arche.interchange.diagonals"]
    validation = run_tool("validate_atoms.py", "--report")
    assert validation.returncode == 0, validation.stderr + validation.stdout
    assert "top-interchange" in validation.stdout


def test_find_the_prompt_the_shift_and_the_promised_result():
    source = read("B.x6.4")
    assert source["passage"] == "B.p142-145"
    assert source["successors"]["intact"] == "x.top.interchange.intact"
    assert source["occurrences"]["B.x6.4"]["role"] == "prompt"
    assert source["occurrences"]["B.x6.4"]["printed"] == [145, 145]
    assert source["occurrences"]["B.x6.4"]["pdf"] == [144, 144]
    shift = read("top.interchange.shift")
    assert "B.p126-129.shift" in shift["appearances"]
    assert shift["occurrences"]["B.p126-129.shift"]["label"] == "Theorem 6.4"
    theorem = read("top.interchange.sphere")
    assert "B.p134-137.higher" in theorem["appearances"]
    assert theorem["occurrences"]["B.p134-137.higher"]["label"] == "Theorem 6.6"
    assert read("top.interchange.missing.witness")["appearances"] == ["arche.interchange.lights"]
    assert read("x.top.interchange.intact.solution")["appearances"] == ["arche.interchange.return"]


def test_review_the_imports_with_the_condition_on_sphere_classes_visible():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p142-145")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    assert report["rows"]["B.x6.4"]["source"] == "mapped"
    assert report["rows"]["B.x6.4"]["answers"] == []
    checks = report["formal"]["checks"]
    for part, declaration in [
        ("laws", "diagonals"), ("descent", "descend"), ("unit", "units"),
        ("cuts", "onClasses"), ("double", "doubleLoops"), ("higher", "higher"),
        ("sphere", "sphere"),
    ]:
        proof = checks[f"top.interchange.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.Interchange.{declaration}"
        assert proof["test"] == "tests/interchange.lean"
    assert "bijection" in checks["top.interchange.sphere.proof"]["scope"]
