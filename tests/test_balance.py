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
