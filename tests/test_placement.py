"""The questions of the placement: tools/placement.py and library/placement."""
import shutil

import yaml

from tools import placement

# A statement that the page of fixed-points/congruence is about.
SHOWN = "grp.actions.orbits-partition"


def test_the_questions_are_in_order():
    errors, _ = placement.check()
    assert errors == []
    assert placement.check_steps()[0] == []
    assert placement.check_paths() == []


def test_what_is_wrong_is_found(tmp_path):
    for part in ("docs/proposals/levels/designs", "library/atoms", "library/drills", "library/developments"):
        (tmp_path / part).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / part).symlink_to(placement.ROOT / part)
    shutil.copytree(placement.ROOT / "library/placement", tmp_path / "library/placement")
    file = tmp_path / "library/placement/groups.yaml"
    d = yaml.safe_load(file.read_text())
    r = d["readings"]
    r["homs/no-such"] = [{"drill": "placement/one-power"}]
    r["homs/kernels"][0] = {"drill": "no/such"}
    r["homs/diamond"][0] = {"check": "dev.grp.homs.kernel.which-subgroups.check-02", "needs": ["no-such"]}
    r["fibres/orbit-map"][1].pop("needs")
    r["group-laws/brackets"][0] = {"drill": "placement/which-are-groups"}
    del r["index/index-two"]
    file.write_text(yaml.safe_dump(d))
    found = "\n".join(placement.check(tmp_path)[0])
    for part in ("no such reading", "no drill no/such", "belongs to another reading", "no-such is not in background", "speaks of permutations",
                 "is asked for", "needs index/index-two, which has no questions"):
        assert part in found


def test_a_wrong_step_is_found(tmp_path):
    for part in ("docs/proposals/levels/designs", "library/drills", "library/atoms", "library/developments"):
        (tmp_path / part).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / part).symlink_to(placement.ROOT / part)
    shutil.copytree(placement.ROOT / "library/placement", tmp_path / "library/placement")
    file = tmp_path / "library/placement/steps/groups.yaml"
    d = yaml.safe_load(file.read_text())
    deepen = d["deepen"]
    deepen["homs/diamond"][0]["to"] = "grp.products.crt"
    deepen["index/index-two"][0].pop("ask")
    deepen["index/small-index"][0]["to"] = "homs/no-such"
    deepen["fixed-points/congruence"][0]["to"] = SHOWN
    deepen["fibres/equal-cosets"][1].pop("needs")
    deepen["homs/diamond"][0]["after"] = ["homs/unknown"]
    file.write_text(yaml.safe_dump(d))
    errors, stale = placement.check_steps(tmp_path)
    assert stale == [f"fixed-points/congruence to {SHOWN}"]
    found = "\n".join(errors)
    for part in ("two steps to grp.products.crt", "needs its question", "not a written reading", "no link of the library joins it and grp.products.crt", "homs/unknown has no questions"):
        assert part in found


def test_a_wrong_path_is_found(tmp_path):
    (tmp_path / "library/paths").mkdir(parents=True)
    (tmp_path / "library/placement").symlink_to(placement.ROOT / "library/placement")
    path = {"id": "x", "title": "X", "question": "What?", "about": "An odd $ sign.", "for": {"cooking": "Soup."}, "stations": [{"title": "A", "read": ["no/where"], "why": "So."}, {"title": "B", "read": []}]}
    (tmp_path / "library/paths/ideas.yaml").write_text(yaml.safe_dump({"backgrounds": {}, "paths": [path]}))
    errors = "\n".join(placement.check_paths(tmp_path))
    for part in ("cooking", "no/where", "a station of x", "odd number of dollar signs"):
        assert part in errors
