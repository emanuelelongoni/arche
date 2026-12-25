"""tools/shape.py on small libraries whose answers are known."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import shape  # noqa: E402


def lib(**atoms):
    """name=(kind, requires, extra fields)"""
    out = {}
    for i, (kind, needs, *extra) in atoms.items():
        out[i] = {"id": i, "kind": kind, "body": "", "references": [], "requires": [{"atom": n} for n in needs],
                  **(extra[0] if extra else {})}
    return out


TWO = lib(a=("statement", []), b=("statement", []), t=("statement", []),
          p=("proof", ["a"], {"proves": "t"}), q=("proof", ["b"], {"proves": "t"}))


def test_one_proof_is_enough_to_reach_a_statement():
    atoms = {**TWO, **lib(c=("statement", ["t"]), r=("proof", ["c"], {"proves": "t"}))}
    proofs = shape.by_statement(atoms)
    assert shape.grounded(atoms, proofs) == {"a", "b", "t", "c"}
    assert shape.grounded(atoms, proofs, all) == {"a", "b"}


def test_a_real_circle_is_not_reached():
    atoms = lib(s=("statement", []), t=("statement", []),
                p=("proof", ["t"], {"proves": "s"}), q=("proof", ["s"], {"proves": "t"}))
    assert shape.grounded(atoms, shape.by_statement(atoms)) == set()


def test_unavoidable_is_what_all_proofs_share():
    atoms = {**TWO, **lib(base=("statement", []), a=("statement", ["base"]), b=("statement", ["base"]))}
    sure, bit = shape.unavoidable(atoms, shape.by_statement(atoms))
    assert sure["t"] == bit["t"] | bit["base"]
    assert sure["p"] == bit["p"] | bit["a"] | bit["base"]


def test_routes_and_comparisons():
    proofs = shape.by_statement(TWO)
    assert shape.routes(TWO, proofs) == [("t", {"p": 1, "q": 1}, True)]
    assert shape.uncompared(TWO, proofs) == ["t"]
    said = {**TWO, **lib(c=("comparison", [], {"references": ["p", "q"]}))}
    assert shape.uncompared(said, proofs) == []


def test_a_clash_of_conventions_is_found():
    atoms = lib(d=("definition", [], {"body": "$[a,b] = a b a^{-1} b^{-1}$"}),
                u=("proof", ["d"], {"proves": "t", "body": "$[x, y] = x^{-1}y^{-1}xy$"}))
    assert shape.conventions(atoms)["commutator"][1] == [("u", "d")]


def test_transport_follows_a_likeness():
    like = {"relations": [{"relation": "same-idea-as", "target": "ring.t"}]}
    base = {"relations": [{"relation": "same-idea-as", "target": "ring.u"}]}
    atoms = lib(**{"grp.s": ("statement", ["grp.u"], like), "grp.u": ("statement", [], base),
                   "ring.t": ("statement", ["ring.u"]), "ring.u": ("statement", [])})
    assert shape.transport(atoms, {}) == [("grp.s", "ring.t", "grp.u", ["ring.u"], True)]


def test_a_proof_lacks_what_its_reader_has_not_read():
    home = {"a": "A", "b": "B", "t": "T"}
    assert shape.lacking(TWO, home, {"A"}, "p") == set()
    assert shape.lacking(TWO, home, {"A"}, "q") == {"B"}
    needs = {"A": set(), "B": set(), "T": set()}
    got = shape.ready(TWO, shape.by_statement(TWO), home, needs, [{"A"}, {"B"}, {"T"}, set()])
    assert (got["met"], got["first not ready"], got["none ready"]) == (3, 2, 1)


def test_the_fewest_statements_that_open_a_circle():
    # a -> x and y -> b close a circle between {a, b} and {x, y}
    library = {"pa": ("proof", "a", {"x"}), "py": ("proof", "y", {"b"})}
    proofs = {"a": ["pa"], "y": ["py"]}
    assert ("a", "y") in shape.cuts(["a", "b"], ["x", "y"], proofs, library)
    assert shape.cuts(["a", "b", "c"], ["x", "y"], proofs, library) == [("a",), ("b",)]
    library["other"], proofs["a"] = ("proof", "a", set()), ["pa", "other"]
    assert shape.cuts(["a", "b"], ["x", "y"], proofs, library) == [()]
