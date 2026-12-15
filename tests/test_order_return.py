"""Public cross-edition traces of the order exercise."""
import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_one_task_three_exercise_starts_and_one_distinct_transfer():
    task = "x.order.transport.pair"
    starts = {"L.xB.9": (453, 359.8), "R.xB.9": (217, 652.8), "F.xA.9": (227, 254.4)}
    for unit, (page, y) in starts.items():
        record = read(unit)
        heading = record["occurrences"][unit]
        assert (heading["pdf"], heading["y"]) == ([page, page], y)
        assert record["successors"]["intact"] == task
        assert record["successors"]["solution"] == task + ".solution"
    back = read(task)
    assert set(back["appearances"]) == set(starts)
    assert back["unit"] == "L.xB.9"
    assert {row["unit"] for row in back["other_editions"]} == {"R.xB.9", "F.xA.9"}
    changed = read("F.x5.13")
    assert changed["successors"]["intact"] != task
    assert changed["occurrences"]["F.x5.13.answer"]["role"] == "supplied-answer"


def test_import_alias_cannot_take_a_live_name_from_another_edition(tmp_path):
    task = "x.order.transport.pair"
    owner = read("L.xB.9")
    rows = {name: dict(row, id=name, parts={p: owner["successors"][p] for p in row["parts"]})
            for name, row in owner["occurrences"].items() if "pdf" in row}
    reading = tmp_path / "reading.json"

    def import_as(alias):
        rows["L.xB.9"]["id"] = alias
        reading.write_text(json.dumps(dict(owner["edition"], occurrences=list(rows.values()))))
        result = run_tool("source.py", task, "--import", str(reading))
        return result.returncode, json.loads(result.stdout)

    for name in ("L.xB.9", "reader.exercise-nine"):
        status, report = import_as(name)
        assert status == 0
        assert report["aliases"][name] == "L.xB.9"
    for name in ("R.xB.9", "F.x5.13", "x.order.transport.reverse", "grp.order.poset"):
        status, report = import_as(name)
        assert status == 1, name
        assert report["error"] == "conflicting-alias"
        assert "aliases" not in report
