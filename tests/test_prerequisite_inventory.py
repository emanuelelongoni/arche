import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent.parent / "tools"))
import prerequisite_inventory as inventory  # noqa: E402


def row(key, other):
    path = f"library/atoms/test/{key}.yaml"
    return dict(id=key, path=path, blob_sha=key, decision="requires", requires=[{"atom": other}])


def test_combined_cycles_have_their_source_rows():
    keys = ["grp.a", "x.grp.a.solution", "grp.b", "x.grp.b.solution"]
    rows = [row(key, keys[i ^ 1]) for i, key in enumerate(keys)]
    atoms = {key: dict(kind="proof", source={"path": "test"}) for key in keys}
    blobs = {r["path"]: r["blob_sha"] for r in rows}
    jobs = [(inventory.lane(r["path"]), r["id"] + ":1", r) for r in rows]
    checks = inventory.reconcile(atoms, blobs, jobs, [])
    assert len(checks["packets"]) == 302
    assert set(checks["packets"].values()) == {"unknown"}
    assert len(checks["problems"]) == 2
    assert {edge[2] for p in checks["problems"] for edge in p["edges"]} == {k + ":1" for k in keys}
    assert all("requires" not in a for a in atoms.values())


def test_prior_evidence_tracks_exact_source():
    answer = row("grp.a", "grp.b")
    record = dict(packet="p002", status="answered", owner="groups", evidence="archive", answers=[answer])
    data = [dict(packet="p001", status="issued", owner="other", evidence="catalogue"), record]
    packets, old = inventory.history(data, {answer["path"]: "new"})
    assert packets["p001"] == "issued" and packets["p002"] == "answered"
    assert not old["grp.a"][0]["current"]
    assert inventory.history(data, {answer["path"]: "grp.a"})[1]["grp.a"][0]["current"]
    with pytest.raises(ValueError):
        inventory.history(data + [record], {})


def test_stale_duplicate_and_invalid_target_stay_out():
    a, b = row("grp.a", "missing"), row("grp.b", "grp.a")
    jobs = [("groups", "one", a), ("groups", "two", a), ("groups", "three", b)]
    atoms = {k: dict(kind="proof", source={"path": "test"}) for k in ["grp.a", "grp.b"]}
    result = inventory.reconcile(atoms, {a["path"]: "grp.a"}, jobs, [])
    assert [r["problem"] for r in result["problems"]] == ["invalid targets", "duplicate", "stale source"]


def test_refuted_path_has_attribution():
    atoms = {"grp.a": dict(kind="proof", requires=[dict(atom="grp.b")], source={"path": "test"}),
             "grp.b": dict(kind="refuted-claim", source={"path": "test"})}
    problem, = inventory.graph_issues(atoms, {"grp.a": "one"})
    assert problem["edges"] == [("grp.a", "grp.b", "one")]


def test_conflicting_versions_need_an_integrator():
    answer = row("grp.a", "grp.b")
    records = [dict(packet=packet, status="answered", owner="groups", evidence="archive",
                    answers=[dict(answer, decision=decision)])
               for packet, decision in (("p003", "none"), ("p004", "requires"))]
    result = inventory.reconcile({}, {answer["path"]: "grp.a"}, [], records)
    assert result["problems"] == [dict(problem="conflicting prior decisions", source="grp.a",
                                       packets=["p003", "p004"])]


def test_hint_dependencies_checked_separately():
    atoms = {"a": dict(kind="proof", source={"path": "test"},
                       task={"hints": [{"requires": ["b"]}]}),
             "b": dict(kind="refuted-claim", source={"path": "test"})}
    with pytest.raises(ValueError, match="a hint 1: refuted-claim"):
        inventory.check_prerequisites(atoms, {"a"})
    assert "requires" not in atoms["a"]
