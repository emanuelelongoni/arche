"""M088 keeps the acting group separate from the set of Sylow subgroups."""
import yaml

from conftest import REPO, run_tool


def read(key):
    path = REPO / "library/atoms/fixed-points" / f"{key}.yaml"
    return yaml.safe_load(path.read_text())


def test_counting_does_not_require_the_sylow_application_or_a_choice_of_seat():
    report = run_tool("validate_atoms.py", "--report")
    assert report.returncode == 0, report.stderr + report.stdout
    assert "| fixed-points |" in report.stdout
    answer = read("x.grp.fixed.count.solution")
    assert answer["solves"] == "x.grp.fixed.count"
    uses = {item["atom"] for item in answer["requires"]}
    assert {"grp.actions.orbit-stabiliser-finite-count", "grp.actions.orbit-equation"} <= uses
    assert not any(key.startswith(("grp.sylow.", "x.grp.fixed.seats")) for key in uses)


def test_the_actor_is_restricted_before_using_the_congruence():
    proof = read("grp.fixed.sylow.proof")
    assert proof["proves"] == "grp.fixed.sylow"
    uses = {item["atom"] for item in proof["requires"] if item["capability"] == "apply"}
    assert {"grp.sylow.normaliser-p-elements", "grp.actions.fixed-point-congruence"} <= uses
    assert uses.isdisjoint({"grp.sylow.conjugacy", "grp.sylow.counting"})
    assert read("grp.fixed.all.proof")["proves"] == "grp.fixed.all"
    assert read("grp.fixed.even.witness")["refutes"] == "grp.fixed.even"
    return_inputs = {item["atom"] for item in read("x.grp.fixed.sylow.solution")["requires"]}
    assert "grp.fixed.protect" in return_inputs
    assert "x.grp.fixed.seats.solution" not in return_inputs
    for task in ("x.grp.fixed.seats", "x.grp.fixed.count", "x.grp.fixed.sylow"):
        assert read(task + ".solution")["solves"] == task
        assert all(hint["requires"] for hint in read(task)["task"]["hints"])
