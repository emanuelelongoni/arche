"""Roman IV's two blue 2s and the distinction between reversal and recovery."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_second_blue_two_follows_three_and_the_missing_directions_are_ours():
    result = read("F.x5.3.answer")
    prompt = result["occurrences"]["F.x5.3"]
    answer = result["occurrences"]["F.x5.3.answer"]
    assert prompt["pdf"] == answer["pdf"] == [134, 134]
    assert prompt["printed"] == answer["printed"] == [137, 137]
    assert (prompt["label"], prompt["y"]) == ("3", 364.5)
    assert (answer["label"], answer["y"]) == ("2", 441.3)
    assert answer["pairing"]["prompt"] == "F.x5.3"
    assert result["successors"]["intact"] == "x.fld.fixing.one"
    assert read("x.fld.fixing.one.solution")["appearances"] == ["arche.fixing.one"]
    assert result["occurrences"]["arche.fixing.one"]["role"] == "independent-solution"


def test_original_diagram_keeps_the_two_prime_example_as_a_distinct_source():
    result = read("F.p116-119.fixing")
    assert result["assignment"] == "M044"
    ex = result["occurrences"]["F.fixing.primes"]
    assert ex["pdf"] == [119, 120] and ex["printed"] == [122, 123]
    assert result["occurrences"]["F.fixing.figure"]["y"] == 300.5
    for part in ["diamond", "order", "base"]:
        q = read("x.fld.fixing." + part)
        assert q["occurrences"]["arche.fixing." + part]["role"] == "original-practice"
        assert read("x.fld.fixing." + part + ".solution")["appearances"] == [
            "arche.fixing." + part + ".answer"]


def test_the_checklist_needs_no_galois_input_and_the_diagram_does():
    from conftest import REPO
    import yaml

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

    test = prerequisites("fld.fixing.checklist.proof")
    assert {"fld.return.fixing", "fld.return.comparison.proof"} <= test
    assert test.isdisjoint({"order.transport.field-input", "fld.choices.normal", "fld.fixing.rows"})
    assert "fld.fixing.recovery" not in prerequisites("fld.fixing.reverse.proof")
    assert "fld.fixing.signs" not in prerequisites("x.fld.fixing.diamond")
    assert "fld.fixing.rows" not in prerequisites("x.fld.fixing.base")
    assert "grp.cosets.index" not in prerequisites("x.fld.fixing.one")
    assert "fld.fixing.audit" not in prerequisites("x.fld.fixing.one")
    assert {"x.order.transport.fields.solution", "order.transport.field-input",
            "fld.fixing.groups"} <= prerequisites("fld.fixing.bounds.proof")
    assert {"fld.fixing.squares", "fld.fixing.rows",
            "fld.fixing.recovery"} <= prerequisites("x.fld.fixing.base.solution")
    assert "order.transport.field-input" not in prerequisites("fld.fixing.groups.proof")


def test_all_eleven_proof_records_have_scoped_imports_and_no_release_is_inferred():
    for key, count, tasks in [("F.p116-119", 9, 3), ("F.p132-135", 2, 1)]:
        result = run_tool("work.py", "coverage", "--edition", "F", "--passage", key)
        assert result.returncode == 0, result.stderr + result.stdout
        report = json.loads(result.stdout)
        checks = {name: item for name, item in report["formal"]["checks"].items()
                  if name.startswith("fld.fixing.")}
        assert len(checks) == count
        for item in checks.values():
            assert item["status"] == "scope-limited"
            assert item["test"] == "tests/fixing.lean"
            assert item["declaration"].startswith("Arche.Fixing.")
        assert report["practice"] == {"of": tasks, "with_solution": tasks, "missing": 0}
        assert report["release"]["completed"] == 0
