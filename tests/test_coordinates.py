"""Roman I. Compare the source conventions with the claims a reader can use."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_both_coefficient_tests_and_the_repaired_desk():
    report = read("lin.coords.test")
    assert report["appearances"][:3] == [
        "L.p069-072.zero", "L.p073-076.representation", "L.p073-076.basis"]
    assert report["occurrences"]["L.p069-072.zero"]["pdf"] == [71, 71]
    assert report["occurrences"]["L.p073-076.basis"]["printed"] == [61, 61]
    mix = read("lin.coords.spare.witness")
    assert mix["appearances"] == ["arche.coords.mix.answer"]
    assert mix["atoms"]["lin.coords.spare"]["kind"] == "refuted-claim"
    assert mix["occurrences"]["arche.coords.mix"]["role"] == "original-practice"
    assert mix["successors"]["mix.solution"] == "x.lin.coords.mix.solution"


def test_follow_the_missed_position_and_the_separate_choice_step():
    track = read("lin.coords.missed")
    assert track["occurrences"]["L.p073-076.pulses"]["pdf"] == [74, 74]
    assert track["successors"]["track.solution"] == "x.lin.coords.track.solution"
    assert track["occurrences"]["arche.coords.track.answer"]["role"] == "independent-solution"
    maximal = read("lin.coords.between.proof")
    assert maximal["occurrences"]["L.p073-076.existence"]["printed"] == [63, 63]
    assert maximal["occurrences"]["L.p447-450.zorn"]["pdf"] == [447, 447]
    assert maximal["occurrences"]["L.p447-450.zorn"]["label"] == "Theorem B.8"
    end = read("x.lin.coords.slip.solution")
    assert end["appearances"] == ["arche.coords.slip.answer"]


def test_find_imports_on_their_owning_passages_and_the_appendix_link():
    checks = {}
    for unit in ["L.p049-052", "L.p073-076"]:
        report = run_tool("work.py", "coverage", "--edition", "L", "--passage", unit)
        assert report.returncode == 0, report.stderr + report.stdout
        data = json.loads(report.stdout)
        checks.update(data["formal"]["checks"])
        assert data["practice"]["missing"] == 0
    for part, declaration in [
        ("test", "settings"), ("recover", "recover"), ("desks", "bothBases"),
        ("solo", "solo"), ("independent", "independent"), ("tracks", "tracks"),
        ("missed", "missed"), ("empty", "emptyDesk"), ("gather", "gather"),
        ("between", "between"),
    ]:
        imported = checks[f"lin.coords.{part}.proof"]
        assert imported["status"] == "scope-limited"
        assert imported["declaration"] == f"Arche.Coordinates.{declaration}"
        assert imported["test"] == "tests/coordinates.lean"
    appendix = run_tool("work.py", "coverage", "--edition", "L", "--passage", "L.p447-450")
    assert appendix.returncode == 0, appendix.stderr + appendix.stdout
    links = json.loads(appendix.stdout)["rows"]["L.p447-450"]["backlinks"]
    assert links["L.p073-076.existence"]["occurrences"] == ["L.p447-450.zorn"]
