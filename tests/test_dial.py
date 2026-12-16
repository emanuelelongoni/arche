"""Enter the circle investigation at a single draft, without a previous visit."""

import yaml

from conftest import REPO


def record(name):
    key = f"top.gear.{name}"
    file, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(file.read_text())


def needs(item):
    return {link["atom"]: link["capability"] for link in item["requires"]}


def test_start_with_the_film_or_the_lifting_argument():
    task = record("lap")
    assert {"top.gear.dials", "top.loops.paths", "grp.actions.stabiliser",
            "grp.actions.transitive-action"} <= needs(task).keys()
    pause, play = task["task"]["hints"]
    assert "top.gear.dials" in needs(pause)
    assert needs(play)["top.gear.lifting"] == "apply"
    for entry in task, pause, play:
        assert not any(key.endswith((".proof", ".solution", ".witness")) for key in needs(entry))
    assert needs(record("follow"))["top.gear.dials"] == "read"
    for name in "follow.proof", "lap.solution":
        assert needs(record(name))["top.gear.lifting"] == "apply"
    witness = record("unmarked.witness")
    assert witness["refutes"] == "top.gear.unmarked"
    assert witness["refutes"] not in needs(witness)
    assert needs(witness)["top.gear.follow.proof"] == "apply"
    assert record("lap.solution")["solves"] == task["id"]


def test_repair_from_the_log_without_opening_the_film_solution():
    task = record("repair")
    assert {"grp.pointed.pointing", "grp.actions.coset-action", "top.gear.dials"} <= needs(task).keys()
    commands, strip = task["task"]["hints"]
    assert "grp.actions.action" in needs(commands)
    assert needs(strip)["top.gear.rescale"] == "apply"
    for entry in task, commands, strip:
        assert not any(key.endswith((".proof", ".solution", ".witness")) for key in needs(entry))
    for name in "marked", "marked.proof", "repair.solution":
        assert {"grp.pointed.pointing", "grp.actions.coset-action"} <= needs(record(name)).keys()
    for name in "rebuild.proof", "repair.solution":
        uses = needs(record(name))
        assert uses["top.gear.rescale"] == "apply"
        assert uses["top.gear.marked.proof"] == "apply"
    assert record("repair.solution")["solves"] == task["id"]
    assert needs(record("motion.proof"))["top.gear.winding"] == "apply"
    assert needs(record("motion.proof"))["top.gear.lifting"] == "apply"
    assert needs(record("returns.proof"))["top.gear.motion.proof"] == "apply"
