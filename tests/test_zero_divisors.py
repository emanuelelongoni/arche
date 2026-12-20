"""Follow both editions from the public drafts to the cancellation test."""
import json

from conftest import run_tool


def read(tool, *args):
    report = run_tool(tool, *args)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def test_same_ring_convention_distinct_left_zero_divisor_predicates():
    ring = read("source.py", "ring.divisors.ring")
    assert set(ring["appearances"]) == {"R.p009-012.ring", "A.p142-145.ring"}
    assert ring["occurrences"]["R.p009-012.ring"]["pdf"] == [12, 13]
    aluffi = read("source.py", "A.p142-145.divisors")
    roman = read("source.py", "R.p021-024.divisors")
    assert aluffi["assignment"] == "M050"
    assert roman["assignment"] == "M037"
    for record, author, pdf, printed, y in (
        (aluffi, "aluffi", 145, 122, 91.2), (roman, "roman", 22, 11, 286.1)
    ):
        definition = record["occurrences"][record["unit"]]
        assert (definition["pdf"], definition["printed"], definition["y"]) == (
            [pdf, pdf], [printed, printed], y
        )
        assert read("source.py", "ring.divisors." + author)["appearances"] == [record["unit"]]


def test_follow_the_proof_without_attributing_the_new_tasks_to_either_book():
    aluffi = read("source.py", "ring.divisors.left.proof")
    assert aluffi["appearances"] == ["A.p142-145.subtract"]
    assert aluffi["occurrences"]["A.p142-145.subtract"]["y"] == 231.6
    assert aluffi["occurrences"]["arche.divisors.right"]["role"] == "independent-solution"
    for task in ["sentence", "matrix"]:
        report = read("source.py", "ring.divisors." + task)
        exercise = report["occurrences"]["arche.divisors." + task]
        assert exercise["role"] == "original-practice"
        assert "pdf" not in exercise
        coverage = read("work.py", "coverage", "--edition", "R", "--passage", "R.p021-024",
                        "--unit", "R.p021-024", "--part", "R.p021-024.divisors/" + task)
        assert coverage["detail"]["solutions"] == ["ring.divisors." + task + ".solution"]
    assert read("source.py", "R.x1.6")["successors"]["intact"] == "x.ring.unique-left-identity"
