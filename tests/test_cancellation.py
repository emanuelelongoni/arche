"""Follow Smith's cancellation tests and their limits through the public catalogue."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_same_two_statuses_across_the_two_obstructions():
    report = read("cat.cancel.balance.witness")
    inverse = report["occurrences"]["S.p088-091.two"]
    balance = report["occurrences"]["S.p092-095.failure"]
    assert inverse["pdf"] == [89, 89] and inverse["printed"] == [71, 71]
    assert balance["section"] == "9.1" and balance["pdf"] == [92, 92]
    assert inverse["order"] < balance["order"]
    assert report["appearances"] == [
        "S.p088-091.two", "S.p092-095.failure", "arche.cancel.file.answer"
    ]
    assert report["successors"]["balance"] == "cat.cancel.balance"
    assert report["atoms"]["cat.cancel.file"]["kind"] == "problem"


def test_follow_the_two_set_tests_from_the_individual_implications():
    mono = read("cat.cancel.injective")
    epi = read("cat.cancel.surjective")
    assert mono["appearances"][:2] == ["S.p084-087.pointwise", "S.p084-087.singleton"]
    assert epi["appearances"][:2] == ["S.p084-087.reach", "S.p084-087.colour"]
    assert epi["occurrences"]["S.p084-087.colour"]["label"] == "Theorem 15"
    assert epi["occurrences"]["arche.cancel.sets.answer"]["role"] == "independent-solution"
    assert epi["successors"]["edges.proof"] == "cat.cancel.edges.proof"


def test_distinguish_the_source_result_from_the_loop_proof_and_return():
    report = read("cat.cancel.loop")
    assert report["occurrences"]["S.p088-091.left"]["label"] == "Theorem 18(1), epic half"
    proof = read("cat.cancel.loop.proof")
    assert proof["appearances"] == ["arche.cancel.split.answer"]
    assert report["occurrences"]["S.p100-103.ends"]["pdf"] == [100, 100]
    assert report["occurrences"]["S.p096-099.singleton"]["printed"] == [81, 82]
    result = run_tool("work.py", "coverage", "--edition", "S", "--unit", "S.p084-087")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["S.p084-087.cancel"]["parts"]
    for part in ["file", "sets", "ends", "split"]:
        assert parts[part]["solutions"] == [f"cat.cancel.{part}.solution"]


def test_find_each_scoped_proof_import_on_the_owner_passage():
    result = run_tool("work.py", "coverage", "--edition", "S", "--passage", "S.p084-087")
    assert result.returncode == 0, result.stderr + result.stdout
    checks = json.loads(result.stdout)["formal"]["checks"]
    for part, declaration in [
        ("moves", "moveLaws"), ("injective", "monoSet"), ("surjective", "epiSet"),
        ("set", "balancedSet"), ("edges", "emptyCases"), ("statuses", "orderEnds"),
        ("empty", "initialSet"), ("singleton", "terminalSet"), ("loop", "loop"),
    ]:
        proof = checks[f"cat.cancel.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.Cancellation.{declaration}"
        assert proof["test"] == "tests/cancellation.lean"
