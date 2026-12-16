"""Follow Smith's two-stage argument through its public source records."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_same_theorem_across_the_announcement_and_proof():
    proof = read("cat.pullback.square.proof")
    assert proof["unit"] == "S.p206-209.square"
    assert proof["occurrences"]["S.p206-209.square"]["label"] == "Theorem 98"
    assert proof["occurrences"]["S.p206-209.pair"]["pdf"] == [208, 209]
    assert proof["occurrences"]["S.p206-209.pair"]["printed"] == [190, 191]
    assert "S.p206-209.pair" in proof["appearances"]
    assert read("cat.pullback.cancel.proof")["assignment"] == "M019"
    assert read("cat.pullback.cone")["passage"] == "S.p182-185"
    assert read("cat.pullback.corner")["passage"] == "S.p190-193"


def test_distinguish_smith_examples_from_new_timetables_and_groups():
    table = read("cat.pullback.slot.witness")
    assert table["appearances"] == ["arche.ferry.list.answer"]
    assert table["occurrences"]["arche.ferry.list"]["role"] == "original-practice"
    ticket = read("cat.pullback.book")
    assert ticket["occurrences"]["S.p194-197.tickets"]["printed"] == [176, 176]
    assert read("cat.pullback.group.proof")["appearances"] == ["arche.ferry.groups.answer"]
    kernel = read("cat.pullback.kernel.proof")
    assert kernel["occurrences"]["S.p194-197.kernel"]["pdf"] == [195, 196]
    assert kernel["successors"]["groups.solution"] == "cat.pullback.groups.solution"


def test_follow_the_proof_checks_and_each_problem_from_the_passage():
    for unit, names in [
        ("S.p157-160", {"cancel": "cancel"}),
        ("S.p194-197", {"book": "book", "empty": "noSlot", "fibre": "noTrain",
                       "stages": "emptyTour", "group": "groupSquare", "kernel": "kernelSquare"}),
        ("S.p206-209", {"square": "everyCorner"}),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "S", "--passage", unit,
                          "--unit", unit)
        assert result.returncode == 0, result.stderr + result.stdout
        data = json.loads(result.stdout)
        for part, endpoint in names.items():
            status = data["formal"]["checks"][f"cat.pullback.{part}.proof"]
            assert status["status"] == "scope-limited"
            assert status["declaration"] == "Arche.Ferry." + endpoint
            assert status["test"] == "tests/ferry.lean"
        if unit == "S.p194-197":
            reading = data["detail"]["passage_maps"][unit + ".tickets"]
            for name in ["list", "tour", "groups", "return", "contrast"]:
                assert reading["parts"][name]["solutions"] == [f"cat.pullback.{name}.solution"]


def test_smith_66_and_67_each_have_one_location_and_two_scopes():
    locations = ["S.p153-156.rows", "S.p153-156.universal"]
    targets = ["cat.forks.fork", "cat.pullback.equaliser"]
    for loc, label in zip(locations, ["Definition 66", "Definition 67"]):
        source = read(loc)
        occurrence = source["occurrences"][loc]
        assert occurrence["label"] == label
        assert [source["successors"][p] for p in occurrence["parts"]] == targets
    for target in targets:
        reverse = read(target)
        assert reverse["unit"] == locations[0]
        assert reverse["appearances"] == locations
    report = run_tool("work.py", "coverage", "--edition", "S", "--passage", "S.p153-156",
                      "--unit", "S.p153-156")
    assert report.returncode == 0, report.stderr + report.stdout
    coverage = json.loads(report.stdout)
    assert coverage["formal"]["checks"]["cat.forks.equaliser.proof"]["status"] == "scope-limited"
    for label in ["Definition 66", "Definition 67"]:
        all_maps = coverage["detail"]["passage_maps"].values()
        matches = [key for m in all_maps for key, occ in m["occurrences"].items()
                   if occ.get("label") == label]
        assert len(matches) == 1
