"""Follow the two source passages into the new group return and back."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_coordinates_and_distinguish_the_original_challenge():
    counts = read("grp.tally.evaluate")
    assert counts["appearances"][0] == "A.p096-099.tallies"
    assert counts["occurrences"]["A.p096-099.tallies"]["pdf"] == [99, 99]
    assert counts["occurrences"]["A.p096-099.tallies"]["printed"] == [76, 76]
    report = read("grp.tally.lists")
    assert report["occurrences"]["A.p120-123.words"]["pdf"] == [122, 122]
    assert report["occurrences"]["A.p120-123.words"]["printed"] == [99, 99]
    assert report["occurrences"]["arche.tally.question"]["role"] == "original-practice"
    assert report["successors"]["clock.solution"] == "x.grp.tally.clock.solution"
    assert read("grp.tally.same.witness")["appearances"] == ["arche.tally.board"]
    assert read("grp.tally.universal.proof")["appearances"] == ["arche.tally.counter"]


def test_catalogue_checks_both_source_maps_and_their_dependencies():
    report = run_tool("validate_atoms.py", "--report")
    assert report.returncode == 0, report.stderr + report.stdout
    assert "word-counts" in report.stdout


def test_public_report_separates_the_two_source_ranges_and_scoped_imports():
    for passage, endpoints in [
        ("A.p096-099", {"evaluate": "viaCounts"}),
        ("A.p120-123", {
            "descent": "descent", "cancel": "cancel", "allowed": "additiveTest",
            "rows": "sameMatrix", "basis": "reduction", "image": "image",
            "projection": "counter", "universal": "universal", "identify": "quotient",
        }),
    ]:
        report = run_tool("work.py", "coverage", "--edition", "A", "--passage", passage)
        assert report.returncode == 0, report.stderr + report.stdout
        data = json.loads(report.stdout)
        for part, declaration in endpoints.items():
            check = data["formal"]["checks"][f"grp.tally.{part}.proof"]
            assert check["status"] == "scope-limited"
            assert check["declaration"] == f"Arche.WordCounts.{declaration}"
            assert check["test"] == "tests/word_counts.lean"
