"""Recover the Aluffi proof without private books."""
import json

from conftest import run_tool


def read(tool, *args):
    report = run_tool(tool, *args)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def test_trace_witts_two_page_challenge_to_just_the_cyclotomic_deduction():
    unit = "A.xVII.5.14"
    record = read("source.py", unit)
    question = record["occurrences"][unit]
    assert (question["pdf"], question["printed"], question["y"]) == ([475, 476], [452, 453], 619.2)
    assert question["parts"] == ["intact", "centre", "centralisers", "classes", "deduction", "conclude"]
    assert read("source.py", "x.ring.witt.deduction")["appearances"] == [unit]
    record = read("work.py", "coverage", "--edition", "A", "--unit", unit)
    assert record["detail"]["parts"]["deduction"]["solutions"] == ["x.ring.witt.deduction.solution"]
    assert set(record["unsolved"][unit]) == {"intact", "centre", "centralisers", "classes", "conclude"}
    assert read("work.py", "inventory", "--all")["units"]["A.p476-479"]["continuations"].count(unit) == 1

def test_trace_the_exception_cases_to_their_own_consumer():
    remark = read("source.py", "A.p146-149.wedderburn")
    assert remark["occurrences"]["A.p146-149.wedderburn"]["role"] == "passage"
    square = read("source.py", "A.xIII.2.11")
    assert "∉" in square["atoms"]["x.ring.witt.square"]["body"]
    sixty_four = read("source.py", "A.xIV.2.17")
    assert sixty_four["occurrences"]["A.xIV.2.17"]["parts"] == [
        "intact", "sylow", "unique", "centraliser", "centre", "result"
    ]
    later = read("source.py", "A.xVII.5.16")
    assert later["occurrences"]["A.xVII.5.16"]["pdf"] == [476, 477]
    assert "III.2.11" in later["atoms"]["x.ring.witt.primitive.exceptions"]["body"]
    assert "IV.2.17" in later["atoms"]["x.ring.witt.primitive.exceptions"]["body"]
    assert later["gaps"]["exceptions"]
    assert read("source.py", "ring.witt.read-exponents")["unit"] == "A.xV.2.13"
