"""Follow the two receipts through Smith and the public catalogue."""
import json

import yaml

from conftest import REPO, run_tool


def read(tool, *args):
    report = run_tool(tool, *args)
    assert report.returncode == 0, report.stderr + report.stdout
    return json.loads(report.stdout)


def test_trace_both_tasks_and_the_order_test_without_claiming_smiths_proof():
    source = read("source.py", "cat.receipts.test")
    assert source["assignment"] == "M028"
    rule = source["occurrences"]["S.p474-477.relative"]
    assert rule["pdf"] == [477, 477] and rule["printed"] == [459, 459]
    assert rule["section"] == "48.5" and rule["y"] == 388.5
    assert "equaliser" in source["gaps"]
    for part in ("desk", "fork"):
        task = f"x.cat.receipts.{part}"
        trace = read("source.py", task)
        assert trace["appearances"] == [f"arche.receipts.{part}"]
        assert trace["occurrences"][trace["appearances"][0]]["role"] == "original-practice"
        assert trace["successors"][part + ".solution"] == task + ".solution"
        witness = trace["successors"][part + ".witness"]
        assert trace["atoms"][witness]["kind"] == "witness"


def test_find_the_arrow_and_distinguish_the_scope_of_foundations():
    for part, page, y in (("square", 440, 528.4), ("scope", 459, 153.1),
                          ("complement", 471, 570.4), ("negative", 473, 211.1),
                          ("sub", 479, 362.1), ("points", 486, 467.5),
                          ("choice", 492, 271.7), ("arena", 495, 200.7),
                          ("etcs", 498, 367.1), ("size", 514, 412.9)):
        data = read("source.py", f"cat.receipts.{part}")
        loc = data["occurrences"][data["appearances"][0]]
        assert (loc["pdf"][0], loc["printed"][0], loc["y"]) == (page, page - 18, y)
    assert read("source.py", "cat.receipts.order.proof")["appearances"] == [
        "arche.receipts.support"]
    subsets = read("source.py", "cat.receipts.set.proof")
    assert subsets["appearances"] == ["arche.receipts.subsets"]
    assert subsets["successors"]["image"] == "cat.receipts.image"
    direct = read("source.py", "cat.receipts.excluded.proof-direct")
    assert direct["appearances"] == ["arche.receipts.excluded"]
    assert direct["successors"]["excluded.proof"] == "cat.receipts.excluded.proof"


def test_prerequisites_are_available_at_the_consumer():
    def atom(part):
        name = f"cat.receipts.{part}"
        if part.startswith("x."):
            name = "x.cat.receipts." + part[2:]
        return yaml.safe_load((REPO / "library/atoms/cat-receipts" / (name + ".yaml")).read_text())

    def needs(part):
        return {edge["atom"]: edge["capability"] for edge in atom(part)["requires"]}

    for part, tags in (("desk", ["stages", "both", "test", "negative", "complement"]),
                       ("fork", ["branch", "negative"])):
        task = f"x.{part}"
        for tag in tags:
            for owner in (task, task + ".solution"):
                assert needs(owner)["cat.receipts." + tag] == "apply"
        hints = atom(task)["task"]["hints"]
        assert len(hints) == 2
        for hint in hints:
            assert set(hint["requires"]) == hint["reasons"].keys() <= needs(task).keys()
            assert "cat.receipts." + tags[0] in hint["requires"]
            assert all(hint["reasons"].values())
    for item in ("terminal", "probes", "order"):
        assert needs(item)["cat.receipts.square"] == "read"
        assert needs(item + ".proof")["cat.receipts.square"] == "apply"
    assert needs("probes.proof")["cat.cancel.mono"] == "apply"
    for item in ("set", "set.proof"):
        assert "cat.receipts.sub" in needs(item)
        assert "cat.cues.equivalent" in needs(item)
    assert atom("image.proof")["proves"] == "cat.receipts.image"
    assert atom("image.proof")["lean"]["declaration"] == "Arche.Lessons.Category.Subobjects.subsets"
    assert needs("image")["cat.receipts.sub"] == "read"
    assert needs("set")["cat.receipts.image"] == "read"
    assert needs("set.proof")["cat.receipts.image"] == "apply"
    for item in ("x.fork", "x.fork.solution", "x.desk", "x.desk.solution"):
        assert "cat.receipts.image" not in needs(item)
    classical = "cat.polarity.classical"
    for item in ("set", "lattice"):
        assert needs(item)[classical] == "read"
        assert needs(item + ".proof")[classical] == "apply"
    for item in ("x.desk", "x.desk.solution"):
        assert needs(item)[classical] == "apply"
    listing, greatest = atom("x.desk")["task"]["hints"]
    assert atom("x.desk")["lean"]["declaration"] == "Arche.TwoMaps.fourSets"
    assert classical in listing["requires"] and classical not in greatest["requires"]
    for item in ("x.fork", "x.fork.solution", "fork.witness", "probes.proof", "negative"):
        assert classical not in needs(item)
    assert needs("order.proof")["cat.receipts.probes"] == "apply"
    for proof in ("excluded.proof", "excluded.proof-direct"):
        assert needs(proof)["cat.receipts.order"] == "apply"
        assert needs(proof)["cat.receipts.lattice"] == "apply"
        assert atom(proof)["proves"] == "cat.receipts.excluded"
    for tool in ("cat.receipts.implication", "cat.receipts.test"):
        assert needs("excluded.proof")[tool] == "apply"
        assert tool not in needs("excluded.proof-direct")


def test_public_imports_cover_eight_proofs_without_closing_smith():
    for block, claims in (
        ("S.p438-441", {"terminal.proof": "terminalForm", "probes.proof": "probes",
                        "order.proof": "records"}),
        ("S.p474-477", {"lattice.proof": "lattice", "implication.proof": "implication"}),
        ("S.p478-481", {"excluded.proof": "excluded", "excluded.proof-direct": "excludedDirect",
                        "set.proof": "classicalCase"}),
    ):
        result = read("work.py", "coverage", "--edition", "S", "--passage", block, "--unit", block)
        for part, end in claims.items():
            entry = result["formal"]["checks"][f"cat.receipts.{part}"]
            assert entry["status"] == "scope-limited"
            assert entry["test"] == "tests/receipts.lean"
            assert entry["declaration"] == "Arche.Receipts." + end
        assert result["release"]["completed"] == 0
        if block == "S.p474-477":
            parts = result["detail"]["passage_maps"]["S.p474-477.relative"]["parts"]
            for task in ("desk", "fork"):
                assert parts[task]["solutions"] == [f"x.cat.receipts.{task}.solution"]
