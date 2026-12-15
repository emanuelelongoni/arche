"""Exercise the publicly inspectable M055 scope and the relay to M075."""
import json

from conftest import run_tool


def read(tool, *args):
    result = run_tool(tool, *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_two_digit_arguments_without_claiming_the_later_ring_proofs():
    unit = "A.xVIII.1.19"
    record = read("source.py", unit)
    question = record["occurrences"][unit]
    assert (question["pdf"], question["printed"], question["y"]) == ([521, 522], [498, 499], 560.6)
    assert question["parts"] == ["intact", "representatives", "digits", "units", "local", "valuation"]
    assert "≠" in record["atoms"]["x.ring.residues.units"]["body"]
    assert read("source.py", "ring.residues.digits.proof")["appearances"] == ["arche.residues.digits"]
    answers = read("work.py", "coverage", "--edition", "A", "--unit", unit)
    for part in ["representatives", "digits"]:
        assert answers["detail"]["parts"][part]["solutions"] == [f"x.ring.residues.{part}.solution"]
    assert set(answers["unsolved"][unit]) == {"intact", "units", "local", "valuation"}
    continuation = read("work.py", "inventory", "--all")["units"]["A.p522-522"]
    assert continuation["continuations"].count(unit) == 1


def test_the_ideal_kernel_and_change_of_index_have_different_scopes():
    for index, page, y in [(17, 521, 294.1), (18, 521, 449.1), (20, 522, 236.2), (21, 522, 331.5)]:
        unit = f"A.xVIII.1.{index}"
        occurrence = read("source.py", unit)["occurrences"][unit]
        assert (occurrence["pdf"], occurrence["printed"], occurrence["y"]) == (
            [page, page], [page-23, page-23], y)
    for index, remaining in [(17, {"intact", "polynomial"}), (20, {"intact"}),
                             (21, {"intact", "combine", "product"})]:
        unit = f"A.xVIII.1.{index}"
        answers = read("work.py", "coverage", "--edition", "A", "--unit", unit)
        assert set(answers["unsolved"][unit]) == remaining
    replay = read("source.py", "ring.residues.noncofinal.witness")
    assert replay["unit"] == "A.xVIII.1.20"
    assert replay["atoms"]["ring.residues.noncofinal"]["kind"] == "refuted-claim"
    assert replay["atoms"]["ring.residues.noncofinal.witness"]["kind"] == "witness"
    assert "p + 1" in replay["atoms"]["ring.residues.noncofinal.witness"]["body"]


def test_find_the_slip_repair_and_column_practice_without_making_more_book_exercises():
    unit = "A.xVIII.1.19"
    record = read("source.py", unit)
    for part in ["slip", "binary"]:
        assert part not in record["occurrences"][unit]["parts"]
        practice = read("source.py", f"x.ring.residues.{part}")
        assert practice["occurrences"][practice["appearances"][0]]["role"] == "original-practice"
        answer = read("work.py", "coverage", "--edition", "A", "--unit", unit, "--part", part)
        assert answer["detail"]["solutions"] == [f"x.ring.residues.{part}.solution"]


def test_public_report_links_imports_and_keeps_owner_status_open():
    for index, parts in ((17, ("cone", "kernel")), (19, ("representatives", "digits"))):
        unit = f"A.xVIII.1.{index}"
        report = read("work.py", "coverage", "--edition", "A", "--unit", unit)
        for part in parts:
            step = report["detail"]["parts"][part]["step"]
            check = report["formal"]["checks"][step["argument"]]
            assert check["status"] == "scope-limited"
            assert check["test"] == "tests/residues.lean"
        assert report["release"]["completed"] == 0
