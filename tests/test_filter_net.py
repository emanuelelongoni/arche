"""Bradley, Bryson and Terilla 3.5, as a single challenge and four named demands."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_trace_whole_exercise_and_each_part_back_to_the_start():
    record = read("source.py", "B.x3.5")
    assert record["assignment"] == "M062"
    assert record["passage"] == "B.p071-074"
    rows = record["occurrences"]
    assert rows["B.x3.5"]["parts"] == ["intact"]
    assert rows["B.x3.5"]["y"] == 280.0
    assert rows["B.x3.5.net"]["y"] == 320.4
    for part, position in zip("abcd", (458.5, 494.6, 526.7, 544.7)):
        key = "B.x3.5." + part
        row = rows[key]
        assert (row["pdf"], row["printed"], row["y"]) == ([71, 71], [71, 71], position)
        assert row["role"] == "prompt"
        demand = read("source.py", record["successors"][part])
        assert demand["appearances"] == [key]
    assert all(row["role"] != "supplied-answer" for row in rows.values())
    assert read("source.py", "top.net.saw")["appearances"] == [
        "B.p055-058.teeth", "B.x3.5.a"]
    assert read("source.py", "top.net.filter")["appearances"] == ["B.p059-062.filter"]


def block():
    return read("work.py", "coverage", "--edition", "B", "--passage", "B.p071-074",
                "--unit", "B.x3.5")


def atom(key):
    path, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(path.read_text())


def test_each_part_has_its_own_answer_and_the_two_inclusions_have_separate_dependencies():
    report = block()
    parts = report["detail"]["parts"]
    for key in ["intact", *"abcd"]:
        assert parts[key]["solutions"] == [f"x.top.net.{key}.solution"]
    assert report["release"]["completed"] == 0
    assert read("source.py", "top.net.inward.proof")["appearances"] == ["arche.net.recovery"]
    assert read("source.py", "top.net.replay.witness")["appearances"] == ["arche.net.slow"]
    for key, prerequisites in {
        "x.top.net.a.solution": ["top.net.replay.witness", "top.net.strict.proof"],
        "top.net.directed.proof": ["top.net.marks", "top.net.filter"],
        "top.net.inward.proof": ["top.net.filter", "top.net.record", "top.net.marks"],
        "top.net.outward.proof": ["top.net.filter", "top.net.record", "top.net.marks"],
        "top.net.agree.proof": ["top.net.limits", "top.net.inward.proof", "top.net.outward.proof"]
    }.items():
        deps = {edge["atom"] for edge in atom(key)["requires"] if edge["capability"] == "apply"}
        assert set(prerequisites) <= deps
        assert "cat.cofinal.extension" not in deps


def test_signal_and_switch_practice_do_not_become_printed_questions_or_proof_gates():
    report = block()
    for part in ["switch", "archive"]:
        key = "x.top.net." + part
        appearance = read("source.py", key)
        origin, = appearance["appearances"]
        assert appearance["occurrences"][origin]["role"] == "original-practice"
        assert report["detail"]["parts"][part]["solutions"] == [key + ".solution"]
    deps = {edge["atom"] for edge in atom("top.net.list.witness")["requires"]}
    assert {"top.base.many.proof", "top.base.sizes"} <= deps
    assert "top.base.many.proof" not in {
        edge["atom"] for edge in atom("x.top.net.intact.solution")["requires"]}


def test_public_imports_follow_the_two_inclusions_and_each_other_proof():
    routes = {
        "book": "bookProper", "proper": "recordProper", "strict": "subsequence",
        "directed": "index", "inward": "fromMember", "outward": "fromTail",
        "recover": "recover", "agree": "convergence", "impossible": "impossible",
    }
    report = block()
    for part, name in routes.items():
        check = report["formal"]["checks"][f"top.net.{part}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == "Arche.FilterNet." + name
        assert check["test"] == "tests/filter_net.lean"
    assert report["release"]["completed"] == 0
