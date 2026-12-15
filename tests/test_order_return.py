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
