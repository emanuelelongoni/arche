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
