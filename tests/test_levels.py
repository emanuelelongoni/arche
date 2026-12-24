"""The proposed units of levels 1 to 6: tools/levels.py and docs/proposals/levels."""
import copy

from tools import levels


def test_the_proposal_is_sound_and_its_pages_are_current():
    assert levels.main([]) == 0


def test_a_broken_link_a_second_name_and_a_circle_are_found():
    trees, plan = levels.load()
    trees, plan = copy.deepcopy(trees), copy.deepcopy(plan)
    first, second = [q for *_, q in levels.walk(trees)][:2]
    first["after"], second["after"] = [second["id"]], [first["id"]]
    first["with"] = ["no-such-inquiry"]
    trees[-1]["treatises"][-1]["inquiries"][-1]["readings"][0]["role"] = "ornament"
    plan["turns"].append(plan["turns"][0])
    faults = "\n".join(levels.check(trees, plan))
    for part in ("circular", "no-such-inquiry", "unknown role ornament", "turn named twice"):
        assert part in faults


def test_circle():
    assert levels.circle({"a": ["b", "c"], "b": ["c"], "c": []}) is None
    assert set(levels.circle({"a": ["b"], "b": ["c"], "c": ["b"]})) == {"b", "c"}


def test_an_inquiry_counts_only_in_the_first_iteration_that_takes_it():
    trees, plan = levels.load()
    ids = [i for group in levels.iterations(trees, plan).values() for i in group]
    assert len(ids) == len(set(ids)) == len(levels.walk(trees))
