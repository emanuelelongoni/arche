"""Roman III 7.5(2) and the two chains in 7.3."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_theorem_spans_pages_and_the_two_directions_have_distinct_routes():
    report = read("ring.chains.finish.proof")
    assert report["assignment"] == "M041"
    theorem = report["occurrences"]["R.p183-186.criteria"]
    assert theorem["pdf"] == [184, 185] and theorem["printed"] == [174, 175]
    assert set(theorem["parts"]) == {"finish", "reverse", "maximal"}
    assert report["appearances"] == ["R.p183-186.enlarge"]
    reverse = read("ring.chains.reverse.proof")
    assert reverse["appearances"] == ["R.p183-186.gather"]
    assert reverse["occurrences"]["R.p183-186.gather"]["y"] == 273.1
    assert read("ring.chains.extremes")["occurrences"]["R.p207-210.extremes"]["pdf"] == [209, 209]
    for key in ["list", "count"]:
        task = read("x.ring.chains." + key)
        occurrence, = task["appearances"]
        assert task["occurrences"][occurrence]["role"] == "original-practice"


def test_one_polynomial_exercise_with_an_earlier_appearance_and_its_own_solution():
    report = read("R.x7.3")
    prompt = report["occurrences"]["R.x7.3"]
    answer = report["occurrences"]["R.x7.3.answer"]
    assert prompt["role"] == "prompt" and prompt["y"] == 276.5
    assert answer["role"] == "supplied-answer" and answer["y"] == 300.5
    assert prompt["pdf"] == answer["pdf"] == [195, 195]
    assert report["successors"]["intact"] == "x.ring.chains.variables"
    statement = read("ring.chains.failure")
    assert set(statement["appearances"]) == {"R.p183-186.variables", "R.x7.3", "R.x7.3.answer"}
    assert statement["occurrences"]["R.p183-186.variables"]["pdf"] == [184, 184]
    solution = read("x.ring.chains.variables.solution")
    key, = solution["appearances"]
    assert solution["occurrences"][key]["role"] == "independent-solution"


def test_the_ring_tasks_do_not_require_each_others_answers():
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

    for exercise in ["list", "count", "variables"]:
        task = prerequisites("x.ring.chains." + exercise)
        assert not any(key.endswith((".proof", ".solution", ".witness")) for key in task)
        assert "ring.chains.conditions" in task
    count = prerequisites("x.ring.chains.count.solution")
    assert {"ring.chains.maximal.proof", "ring.chains.uniform.witness",
            "ring.chains.pair.witness", "ring.chains.integers"} <= count
    assert "ring.forced.map" not in count
    forward = prerequisites("ring.chains.finish.proof")
    backward = prerequisites("ring.chains.reverse.proof")
    assert "grp.order.axiom-of-choice" in forward - backward
    assert {"ring.chains.capture.proof", "ring.chains.union.proof"} <= backward - forward
    assert "ring.chains.extremes" not in forward | backward
    assert "ring.chains.evaluation" not in prerequisites("ring.chains.variables-hint1")
    assert "ring.chains.evaluation" in prerequisites("ring.chains.variables-hint2")
    assert "ring.forced.kernel" in prerequisites("ring.chains.separate.proof")
    assert "ring.chains.integers" not in prerequisites("x.ring.chains.variables.solution")


def test_coverage_reports_public_imports_for_all_proofs():
    expected = {
        "R.p046-049": {"multiples": "multiples"},
        "R.p183-186": {
            "union": "gathered", "capture": "settle", "finish": "finish",
            "reverse": "reverseChain", "maximal": "maximalCriterion", "integer-acc": "integers",
        },
        "R.p195-198": {
            "separate": "separate", "failure": "chainFailures", "unfinished": "unfinished",
        },
    }
    for passage, proofs in expected.items():
        result = run_tool("work.py", "coverage", "--edition", "R", "--passage", passage)
        assert result.returncode == 0, result.stderr + result.stdout
        checks = json.loads(result.stdout)["formal"]["checks"]
        for name, declaration in proofs.items():
            item = checks["ring.chains." + name + ".proof"]
            assert item["declaration"] == "Arche.IdealChains." + declaration
            assert item["status"] == "scope-limited"
            assert item["test"] == "tests/ideal_chains.lean"
