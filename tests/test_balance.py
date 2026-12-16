"""Trace an actual occurrence, the changed arrow, and the original transfer."""
import json

from conftest import run_tool


def read(tool, *args):
    report = run_tool(tool + ".py", *args)
    assert report.returncode == 0, report.stderr + report.stdout
    return json.loads(report.stdout)


def test_trace_middle_homology_across_the_page_boundary():
    source = read("source", "A.p194-197.complex")
    assert source["occurrences"]["A.p194-197.complex"]["pdf"] == [197, 197]
    assert source["occurrences"]["A.p198-201.homology"]["printed"] == [178, 178]
    assert source["successors"]["test.proof"] == "mod.balance.test.proof"
    assert read("source", "mod.balance.vanishing")["appearances"] == ["A.p198-201.vanishing"]
    assert read("source", "mod.balance.changed.witness")["appearances"] == [
        "arche.balance.changed"]
    practice = read("source", "x.mod.balance.transfer")
    assert practice["appearances"] == ["arche.balance.transfer"]
    assert practice["occurrences"]["arche.balance.transfer"]["role"] == "original-practice"
    assert practice["successors"]["transfer.solution"] == "x.mod.balance.transfer.solution"


def test_catalogue_checks_both_quotient_arguments_and_their_targets():
    result = run_tool("validate_atoms.py", "--report")
    assert result.returncode == 0, result.stderr + result.stdout
    assert "balance" in result.stdout


def test_credit_the_two_imports_once_and_leave_the_printed_exercises_open():
    report = read("work", "coverage", "--edition", "A", "--passage", "A.p194-197")
    for result in ("test", "vanishing"):
        checked = report["formal"]["checks"][f"mod.balance.{result}.proof"]
        assert checked["status"] == "scope-limited"
        assert checked["declaration"] == f"Arche.Balance.{result}"
        assert checked["test"] == "tests/balance.lean"
    assert report["rows"]["A.p194-197"]["source"] == "partial"
    assert report["rows"]["A.p194-197"]["parts"]["A.p194-197.complex/transfer"] == "draft"
    next_block = read("work", "coverage", "--edition", "A", "--passage", "A.p198-201")
    link = next_block["rows"]["A.p198-201"]["backlinks"]["A.p194-197.complex"]
    assert link["owner"] == "A.p194-197"
    assert "A.p198-201.homology" in link["occurrences"]
    assert "mod.balance.vanishing.proof" not in next_block["formal"]["checks"]
