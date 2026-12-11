"""tools/validate.py, run on the real graph and on copies with one planted fault.

Synthetic choices exercise the viewpoint checks on copies of the analysis graph.
"""
from conftest import run_validate

TS = "graph/nodes/ib-analysis-ii"
A1 = "graph/nodes/ia-analysis-i"


def requires(node: str, reason: str = "Planted by a test to check the validator."):
    """A change that adds one plain requires edge to a node."""
    def change(d):
        d.setdefault("requires", []).append({"node": node, "reason": reason})
    return change


def test_untouched_copy_is_clean(graph):
    r = graph.validate()
    assert (r.returncode, r.errors, r.warnings) == (0, [], []), r.stdout


def test_real_graph_is_clean():
    r = run_validate()
    assert (r.returncode, r.errors, r.warnings) == (0, [], []), r.stdout


def test_file_name_must_match_id(graph):
    path = graph.node_file("a2.metric-open-closed")
    path.rename(path.with_name("a2.misspelled.yaml"))
    r = graph.validate()
    assert r.returncode == 1
    assert r.errors == ["graph/nodes/ib-analysis-ii/a2.misspelled.yaml: file name must be a2.metric-open-closed.yaml"]
    assert r.warnings == []


def test_unknown_requires_target(graph):
    graph.edit_node("a2.metric-open-closed", requires("a2.no-such-node"))
    r = graph.validate()
    assert r.returncode == 1
    assert r.errors == [f"{TS}/a2.metric-open-closed.yaml: requires unknown node a2.no-such-node"]
    assert r.warnings == []


def test_unknown_covers_item(graph):
    graph.edit_node("a2.metric-open-closed", lambda d: d["covers"].append("ib-analysis-ii#no-such-item"))
    r = graph.validate()
    assert r.returncode == 1
    assert r.errors == [f"{TS}/a2.metric-open-closed.yaml: covers unknown item ib-analysis-ii#no-such-item"]
    assert r.warnings == []


def test_cycle_is_reported_under_each_viewpoint(graph):
    # a2.metric-open-closed already depends on a2.metric-limits, so this closes a cycle.
    graph.edit_node("a2.metric-limits", requires("a2.metric-open-closed"))
    r = graph.validate()
    assert r.returncode == 1
    assert r.warnings == []
    assert len(r.errors) == 2
    for vp, err in zip(("classical", "npov"), r.errors):
        prefix = f"viewpoint {vp}: cycle: "
        assert err.startswith(prefix), err
        cycle = err.removeprefix(prefix).split(" requires ")
        assert cycle[0] == cycle[-1], "the printed cycle is closed"
        assert {"a2.metric-limits", "a2.metric-open-closed"} <= set(cycle)


def test_active_node_requires_node_only_in_another_viewpoint(graph):
    # ct.categories has only_in: [npov]; a1.ivt exists in every viewpoint.
    graph.edit_node("a1.ivt", requires("ct.categories"))
    r = graph.validate()
    assert r.returncode == 1
    assert r.errors == [f"{A1}/a1.ivt.yaml: under viewpoint classical, requires ct.categories, "
                        "which does not exist in classical (only_in)"]
    assert r.warnings == []


def install_choice(graph):
    for topic in ("a2.metric-open-closed", "a2.metric-limits"):
        graph.edit_node(topic, lambda d: d["requires"].append({
            "choice": "constructions-route", "default": "concrete",
            "options": {"concrete": [], "initial-final": []}}))


def test_choice_group_options_differ_between_nodes(graph):
    # Give two nodes the same synthetic choice, then rename one option.
    install_choice(graph)
    def rename_option(d):
        (group,) = [r for r in d["requires"] if r.get("choice") == "constructions-route"]
        group["options"]["induced"] = group["options"].pop("initial-final")
    graph.edit_node("a2.metric-open-closed", rename_option)
    r = graph.validate()
    assert r.returncode == 1
    assert r.warnings == []
    assert len(r.errors) == 1
    assert r.errors[0].startswith(f"{TS}/a2.metric-open-closed.yaml: choice constructions-route differs from ")
    assert "options ['concrete', 'induced'] default 'concrete' vs ['concrete', 'initial-final']" in r.errors[0]


def test_viewpoint_picks_nonexistent_option(graph):
    install_choice(graph)
    graph.edit(graph.root / "viewpoints/npov.yaml",
               lambda d: d["choices"].update({"constructions-route": "proper-maps"}))
    r = graph.validate()
    assert r.returncode == 1
    assert r.errors == ["graph/viewpoints/npov.yaml: group constructions-route has no option 'proper-maps'"]
    assert r.warnings == []


def test_redundant_requires_edge_is_a_warning(graph):
    # a2.metric-open-closed reaches a2.metric-space through its other prerequisites in every viewpoint.
    graph.edit_node("a2.metric-open-closed", requires("a2.metric-space"))
    r = graph.validate()
    assert (r.returncode, r.errors) == (0, [])
    assert r.warnings == [f"{TS}/a2.metric-open-closed.yaml: requires a2.metric-space is redundant "
                          "(implied by another prerequisite) in every viewpoint where it is active"]


def test_encompasses_target_that_is_not_an_ancestor_is_a_warning(graph):
    graph.edit_node("a1.ivt", lambda d: d.setdefault("encompasses", []).append(
        {"node": "a2.norms", "weight": 0.5}))
    r = graph.validate()
    assert (r.returncode, r.errors) == (0, [])
    assert r.warnings == [f"{A1}/a1.ivt.yaml: encompasses a2.norms, "
                          "which is not an ancestor under classical, npov"]
