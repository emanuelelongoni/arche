"""Roman III. Distinguish the printed conventions, a comparison and original practice."""

import json
from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_the_ufd_hypothesis_precedes_the_polynomial_comparison():
    prime = read("ring.content.ufd")
    assert prime["assignment"] == "M040"
    theorem = prime["occurrences"]["R.p119-122.ufd"]
    assert theorem["pdf"] == [122, 122] and theorem["y"] == 551.3
    units = read("ring.content.units")
    assert units["occurrences"]["R.p151-154.units"]["pdf"] == [152, 152]
    comparison = read("ring.content.transfer")
    row = comparison["occurrences"]["R.p155-158.transfer"]
    assert row["pdf"] == [158, 159] and row["printed"] == [148, 149]
    assert comparison["successors"][row["parts"][0]] == "ring.content.transfer"
    assert row["y"] == 649.9


def test_reduction_is_optional_for_both_solutions():
    from conftest import REPO
    import yaml

    def prerequisites(key):
        pending, seen = [key], set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            path, = (REPO / "library/atoms").glob("*/" + current + ".yaml")
            pending.extend(e["atom"] for e in yaml.safe_load(path.read_text()).get("requires", []))
        return seen - {key}

    line = prerequisites("x.ring.content.line.solution")
    product = prerequisites("x.ring.content.product.solution")
    proof = prerequisites("ring.content.gauss.proof")
    assert {"ring.content.transfer", "ring.content.naive.witness",
            "ring.content.linear.proof", "ring.content.ufd"} <= line
    assert "ring.content.gauss" in product
    assert not ({"ring.content.transfer", "ring.content.ufd", "ring.forced.rationals"} & product)
    assert "ring.forced.reduction" in proof
    assert "ring.content.unique" not in proof
    assert not ({"ring.forced.reduction", "ring.spec.prime", "ring.split.ideals"} & (line | product))
    for key in ["line", "product"]:
        task = prerequisites("x.ring.content." + key)
        assert not ({"ring.content.gauss", "ring.content.transfer", "ring.content.linear.proof",
                     "ring.content.naive.witness"} & task)


def test_same_passage_distinguishes_roman_proof_and_original_tasks():
    report = read("ring.content.gauss.proof")
    assert report["appearances"] == ["R.p155-158.reduction"]
    assert report["occurrences"]["R.p155-158.reduction"]["pdf"] == [157, 157]
    for part in ["line", "product"]:
        task = read("x.ring.content." + part)
        question, = task["appearances"]
        assert task["occurrences"][question]["role"] == "original-practice"
        solution = read("x.ring.content." + part + ".solution")
        answer, = solution["appearances"]
        assert solution["occurrences"][answer]["role"] == "independent-solution"
        assert "pdf" not in task["occurrences"][answer]
    result = run_tool("work.py", "coverage", "--edition", "R", "--unit", "R.p155-158")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["R.p155-158.gauss"]["parts"]
    for part in ["line", "product"]:
        assert parts[part]["solutions"] == ["x.ring.content." + part + ".solution"]


def test_public_imports_cover_content_degree_and_gauss():
    result = run_tool("work.py", "coverage", "--edition", "R", "--passage", "R.p155-158")
    assert result.returncode == 0, result.stderr + result.stdout
    checks = json.loads(result.stdout)["formal"]["checks"]
    for part, declaration in [("extract", "extractThree"), ("linear", "linear"), ("gauss", "gauss")]:
        item = checks["ring.content." + part + ".proof"]
        assert item["status"] == "scope-limited"
        assert item["declaration"] == "Arche.RingContent." + declaration
        assert item["test"] == "tests/content.lean"
