"""The queue of the programme on illuminating proofs names real theorems, and its order follows the stated rule."""
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import proof_queue  # noqa: E402

SIGNS = {
    "several-cases", "by-contradiction", "tailor-made", "technical-middle",
    "unexplained-exception", "unrelated-proofs", "towards-a-crown",
}


def atom(name, kind="statement", **fields):
    return {"id": name, "kind": kind, "body": "", **fields}


def test_weight_uses_the_shortest_proof_and_counts_users_once():
    atoms = [
        atom("a"),
        atom("a.proof", "proof", proves="a", body="one two three four", requires=[{"atom": "a"}]),
        atom("a.proof-short", "proof", proves="a", body="one two"),
        atom("b", requires=[{"atom": "a"}, {"atom": "a"}]),
    ]
    assert proof_queue.weigh(atoms) == {"a": {"weight": 3, "words": 2, "users": 1, "proofs": 2}}


def test_order_is_by_weight_then_name():
    weights = {"a": {"weight": 1}, "b": {"weight": 5}, "c": {"weight": 5}}
    entries = [{"theorem": name} for name in "acb"]
    assert [entry["theorem"] for entry in proof_queue.ordered(entries, weights)] == ["b", "c", "a"]


@pytest.mark.parametrize("entry", proof_queue.load_queue(), ids=lambda entry: entry["theorem"])
def test_entry(entry):
    name = entry["theorem"]
    assert entry["sign"] in SIGNS
    assert "?" in entry["question"]
    assert list((ROOT / "library/atoms").glob(f"*/{name}.yaml"))
    assert list((ROOT / "library/atoms").glob(f"*/{name}.proof*.yaml"))
    assert entry["state"] in {"waiting", "done"}
    if entry["state"] == "done":
        assert (proof_queue.QUEUE.parent / entry["record"]).is_file()
        if entry["reach"] != "none":
            [path] = (ROOT / "library/atoms").glob(f"*/{entry['reach']}.yaml")
            comparison = yaml.safe_load(path.read_text(encoding="utf-8"))
            assert "\n*How far it reaches*\n" in comparison["body"]
            assert "reach" in [part["id"] for part in comparison["parts"]]
