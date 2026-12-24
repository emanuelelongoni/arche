"""The questions of the placement: tools/placement.py and library/placement."""
import shutil

import yaml

from tools import placement


def test_the_questions_are_in_order():
    errors, _ = placement.check()
    assert errors == []


def test_what_is_wrong_is_found(tmp_path):
    for part in ("docs/proposals/levels/designs", "library/drills", "library/developments"):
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
