"""Trace Roman III 1.8 through its definitions, answer and original transfer."""
import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def atom(key):
    path, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(path.read_text())


def needs(key):
    return {entry["atom"]: entry["capability"] for entry in atom(key)["requires"]}


def test_read_the_ambient_ring_and_the_specific_subring_convention():
    for key, name, page, y in (
        ("ring.seq.ambient", "R.p017-020.sequence", 17, 463.5),
        ("ring.seq.roman", "R.p025-028.subring", 26, 92.8),
    ):
        location = read(key)["occurrences"][name]
        assert (location["pdf"], location["printed"], location["y"]) == (
            [page, page], [page - 11, page - 11], y)
        assert "ring.divisors.ring" in needs(key)
    assert "ring.one-sided-identity" in needs("ring.seq.conventions")
    assert "ring.seq.roman" in needs("ring.seq.conventions")

def test_distinguish_the_three_black_parts_and_the_blue_answer():
    exercise = read("R.x1.8")
    assert exercise["assignment"] == "M037" and exercise["passage"] == "R.p037-040"
    positions = exercise["occurrences"]
    for part, y in (("8", 265.7), ("8a", 277.9), ("8b", 301.9), ("8c", 314.1),
                    ("8.answer", 338.1)):
        line = positions["R.x1." + part]
        assert (line["pdf"], line["printed"], line["y"]) == ([37, 37], [26, 26], y)
    blue = positions["R.x1.8.answer"]
    assert blue["label"] == "8" and blue["role"] == "supplied-answer"
    assert blue["pairing"]["prompt"] == "R.x1.8"
    assert read("ring.seq.printed")["atoms"]["ring.seq.printed"]["refuted_by"] == [
        "ring.seq.printed.witness"]
    for target in ("sparse", "fades", "limited"):
        assert "R.x1.8.answer" in read(f"ring.seq.{target}-identity")["appearances"]
        assert "R.x1.8.answer" not in read(f"ring.seq.{target}-identity.proof")["appearances"]
    assert "ring.seq.printed" not in needs("ring.seq.printed.witness")
    assert atom("x.ring.seq.book.solution")["solves"] == "x.ring.seq.book"


def test_attempts_hints_and_solutions_have_independent_entry_points():
    for task, setting, count in (("book", "ambient", 3), ("pairs", "lines", 2)):
        problem = "x.ring.seq." + task
        solution = problem + ".solution"
        assert atom(solution)["solves"] == problem
        assert "ring.seq." + setting in needs(solution)
        hint = "ring.seq." + ("pair-" if task == "pairs" else "") + "hint"
        for key in [problem, *(hint + str(i + 1) for i in range(count))]:
            assert "ring.seq." + setting in needs(key)
            assert not any(k.endswith((".proof", ".witness", ".solution")) for k in needs(key))
    for name in ("sparse", "fades", "limited"):
        for suffix in ("-closure", "-closure.proof", "-identity", "-identity.proof"):
            assert "ring.seq." + name in needs("ring.seq." + name + suffix)
        assert needs(f"ring.seq.{name}-closure.proof")["ring.seq.negatives.proof"] == "apply"
    for name in ("sparse", "fades"):
        assert needs(f"ring.seq.{name}-identity.proof")["ring.seq.forced.proof"] == "apply"
        assert needs(f"ring.seq.{name}-identity.proof")["ring.seq.single.proof"] == "apply"
    assert "ring.seq.lines" in needs("ring.seq.axis.proof")
    assert atom("ring.seq.product.witness")["refutes"] == "ring.seq.product"
    assert atom("ring.seq.shared.witness")["refutes"] == "ring.seq.shared"
    assert "ring.seq.product" not in needs("ring.seq.product.witness")
    assert "ring.seq.shared" not in needs("ring.seq.shared.witness")
    assert read("x.ring.seq.pairs")["occurrences"]["arche.seq.pairs"]["role"] == "original-practice"


def test_public_work_report_tracks_both_tasks_and_the_checked_proof_inputs():
    result = run_tool("work.py", "coverage", "--edition", "R", "--passage", "R.p037-040",
                      "--unit", "R.x1.8")
    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    for part, task in (("intact", "book"), ("pairs", "pairs")):
        assert report["detail"]["parts"][part]["solutions"] == [f"x.ring.seq.{task}.solution"]
    proofs = {
        "negatives": "negatives", "sparse-closure": "sparseClosure", "fades-closure": "fadesClosure",
        "limited-closure": "limitedClosure", "single": "single", "forced": "forced",
        "sparse-identity": "sparseIdentity", "fades-identity": "fadesIdentity",
        "limited-identity": "limitedIdentity", "linear": "twoLines", "axis": "own",
    }
    for key, name in proofs.items():
        check = report["formal"]["checks"][f"ring.seq.{key}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == "Arche.SequenceRings." + name
