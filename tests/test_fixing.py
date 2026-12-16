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


def direct_inputs(key):
    import yaml
    from conftest import REPO

    atom = yaml.safe_load((REPO / f"library/atoms/fixing/{key}.yaml").read_text())
    return {edge["atom"]: edge["capability"] for edge in atom["requires"]}


def test_the_diagram_reads_back_the_ends_as_well_as_the_three_columns():
    solution = direct_inputs("x.fld.fixing.diamond.solution")
    assert solution["fld.fixing.ends"] == solution["fld.fixing.partners"] == "apply"
    assert "fld.fixing.ends" not in direct_inputs("fld.fixing.groups.proof")


def test_the_short_proofs_have_their_own_notation():
    assert direct_inputs("fld.fixing.generator.proof")["fld.choices.generator"] == "read"
    assert direct_inputs("fld.fixing.checklist.proof")["fld.fixing.notation"] == "read"


def test_degree_two_uses_the_index_identity_in_part_three_of_theorem_524():
    result = read("fld.fixing.degree-index")
    clause = result["occurrences"]["F.fixing.degree-index"]
    assert clause["pdf"] == [113, 113] and clause["printed"] == [116, 116]
    assert clause["y"] == 301.7
    assert result["appearances"] == ["F.fixing.degree-index"]
    assert direct_inputs("fld.fixing.quadratic")["fld.fixing.degree-index"] == "apply"
    assert "fld.fixing.degree-index" not in direct_inputs("fld.fixing.recovery")


def test_two_chain_prompt_states_the_full_test_without_the_witness():
    key = "x.fld.fixing.order"
    trial = read(key)["atoms"][key]["body"]
    assert "y ≤ f(x)" in trial and "x ≤ g(y)" in trial
    assert "constant" not in trial
