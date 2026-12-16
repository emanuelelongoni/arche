"""B 3.10 has one demand and an original proof with an explicit use of completeness."""

import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(key):
    record, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(record.read_text())


def needs(key):
    return {link["atom"]: link["capability"] for link in atom(key)["requires"]}


def test_book_challenge_and_return_to_the_printed_density_convention():
    source = read("B.x3.10")
    assert source["assignment"] == "M062"
    assert source["passage"] == "B.p071-074"
    item = source["occurrences"]["B.x3.10"]
    assert item["role"] == "prompt" and item["label"] == "10"
    assert item["pdf"] == item["printed"] == [72, 72]
    assert item["y"] == 188.4 and item["parts"] == ["book"]
    assert "B.x3.10" in read("x.top.baire.book")["appearances"]
    assert atom("x.top.baire.book.solution")["solves"] == "x.top.baire.book"
    assert "B.p055-058.density" in read("top.baire.density")["appearances"]
    assert atom("top.baire.nested.proof")["proves"] == "top.baire.nested"
    assert needs("x.top.baire.book.solution")["top.baire.nested.proof"] == "apply"
    assert needs("top.baire.nested.proof")["top.baire.complete"] == "apply"
    assert "top.baire.complete" not in needs("top.baire.build.proof")
    assert "top.baire.complete" not in needs("top.baire.cauchy.proof")


def test_enter_each_task_statement_hint_or_solution_on_its_own():
    for key, entry in (("book", "top.baire.complete"),
                       ("rational", "top.baire.rationals"),
                       ("strip", "top.family.line")):
        task = f"x.top.baire.{key}"
        assert needs(task)[entry] == "read"
        assert not any(k.endswith((".proof", ".witness", ".solution")) for k in needs(task))
        solution = task + ".solution"
        assert atom(solution)["solves"] == task
        assert entry in needs(solution)
        for level in (1, 2):
            help = needs(f"top.baire.{key}-hint{level}")
            assert help and not any(k.endswith((".proof", ".solution", ".witness")) for k in help)
    assert needs("top.baire.rational-hint2")["top.family.compact"] == "read"
    assert needs("top.baire.strip-hint2")["top.baire.nested"] == "apply"
    assert needs("top.baire.build.proof")["top.tube.choice"] == "apply"
    assert needs("top.baire.fit.proof")["top.family.compact"] == "apply"
    assert needs("top.baire.fit")["top.family.compact"] == "read"
    assert atom("top.baire.lost.witness")["refutes"] == "top.baire.lost"
    for consumer in ("top.baire.lost.witness", "x.top.baire.strip.solution"):
        assert needs(consumer)["top.baire.puncture.proof"] == "apply"
    assert needs("x.top.baire.rational.solution")["top.baire.lost.witness"] == "apply"
    assert needs("x.top.baire.strip.solution")["top.baire.nested"] == "apply"


def test_import_records_for_the_book_and_its_local_steps():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p071-074",
                      "--unit", "B.x3.10")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    assert report["rows"]["B.x3.10"]["source"] == "mapped"
    assert report["rows"]["B.x3.10"]["answers"] == []
    for part in ("book", "rational", "strip"):
        assert report["detail"]["parts"][part]["solutions"] == [f"x.top.baire.{part}.solution"]
    for step in ("fit", "build", "tail", "cauchy", "keep", "nested", "puncture"):
        check = report["formal"]["checks"][f"top.baire.{step}.proof"]
        assert check["status"] == "scope-limited"
        assert check["test"] == "tests/baire.lean"
        assert check["declaration"] == f"Arche.Baire.{step}"


def test_fitting_a_single_ball_does_not_require_a_sequence_limit():
    assert needs("top.baire.fit.proof")["top.baire.closed"] == "apply"
    assert "top.baire.sequences" not in needs("top.baire.closed")
    assert needs("top.baire.keep.proof")["top.baire.closed-limit"] == "apply"


def test_read_the_listing_rule_without_the_optional_detour_to_sets():
    assert needs("top.baire.count")["cat.cancel.functions"] == "read"


def test_closed_sets_are_available_where_closure_is_first_read():
    for part in ("book-hint2", "rational-hint2", "plan", "density"):
        uses = needs(f"top.baire.{part}")
        assert uses["top.sep.closed-set"] == "read"
        assert uses["top.family.compact"] == "read"
