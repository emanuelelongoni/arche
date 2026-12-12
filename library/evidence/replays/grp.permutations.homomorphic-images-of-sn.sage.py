"""Finite Sage/libGAP replay for the homomorphic-images-of-sn atom family."""

from math import factorial

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap


def check_normal_subgroups():
    for n in (5, 6, 7):
        symmetric = gap.SymmetricGroup(n)
        alternating = gap.AlternatingGroup(n)
        normals = symmetric.NormalSubgroups()
        assert len(normals) == 3, n
        indices = sorted(int(symmetric.Index(subgroup)) for subgroup in normals)
        assert indices == [1, 2, factorial(n)], (n, indices)
        assert len(alternating.NormalSubgroups()) == 2, n
        print(f"n={n}: S_n normal subgroup indices {indices}; A_n has two normal subgroups")


def check_homomorphisms():
    # Keep exhaustive evaluation of the parity rule inside GAP.
    parity_rule = gap.eval("""function(f, even, odd, t, e)
        return ForAll(even, x -> Image(f, x) = e)
           and ForAll(odd, x -> Image(f, x) = t);
    end""")
    odd_elements = gap.eval("function(S, A) return Filtered(Elements(S), x -> not x in A); end")
    square_one_count = gap.eval("G -> Number(Elements(G), x -> x*x = One(G))")
    alternating_five = gap.AlternatingGroup(5)
    for n in (5, 6):
        symmetric = gap.SymmetricGroup(n)
        alternating = gap.AlternatingGroup(n)
        transposition = gap.eval("(1,2)")
        even = alternating.Elements()
        odd = odd_elements(symmetric, alternating)
        targets = (
            ("C2", gap.CyclicGroup(2)),
            ("C6", gap.CyclicGroup(6)),
            ("V4", gap.DirectProduct(gap.CyclicGroup(2), gap.CyclicGroup(2))),
            ("S3", gap.SymmetricGroup(3)),
            ("D4", gap.DihedralGroup(8)),
            ("S4", gap.SymmetricGroup(4)),
            (f"S{n}", symmetric),
        )
        for name, target in targets:
            context = (n, name)
            identity = target.One()
            homs = gap.AllHomomorphisms(symmetric, target)
            noninjective = 0
            for hom in homs:
                if hom.IsInjective():
                    continue
                noninjective += 1
                image_order = int(hom.Image().Size())
                if image_order == 1:
                    continue
                assert hom.Kernel() == alternating and image_order == 2, context
                t = hom.Image(transposition)
                assert t != identity and t * t == identity, context
                assert parity_rule(hom, even, odd, t, identity), context
            assert noninjective == int(square_one_count(target)), context
            alternating_homs = gap.AllHomomorphisms(alternating_five, target)
            for hom in alternating_homs:
                assert hom.IsInjective() or int(hom.Image().Size()) == 1, context
            print(f"S{n} -> {name}: {len(homs)} homomorphisms, {noninjective} noninjective; "
                  f"A5 -> {name}: {len(alternating_homs)} homomorphisms, injective or trivial")


def check_boundary_degrees():
    symmetric = gap.SymmetricGroup(4)
    alternating = gap.AlternatingGroup(4)
    klein_four = gap.Group([gap.eval("(1,2)(3,4)"), gap.eval("(1,3)(2,4)")])
    symmetric_projection = symmetric.NaturalHomomorphismByNormalSubgroup(klein_four)
    alternating_projection = alternating.NaturalHomomorphismByNormalSubgroup(klein_four)
    symmetric_image = symmetric_projection.Image()
    assert int(symmetric_image.Size()) == 6
    assert int(alternating_projection.Image().Size()) == 3
    assert symmetric_image.IsomorphismGroups(gap.SymmetricGroup(3)) != gap.eval("fail")
    assert sorted(int(h.Size()) for h in symmetric.NormalSubgroups()) == [1, 4, 12, 24]
    assert sorted(int(h.Size()) for h in alternating.NormalSubgroups()) == [1, 4, 12]
    print("n=4: quotient image orders 6 and 3, S4/V isomorphic to S3; normal orders "
          "S4: 1, 4, 12, 24; A4: 1, 4, 12")

    for n in (1, 2, 3):
        symmetric = gap.SymmetricGroup(n)
        alternating = gap.AlternatingGroup(n)
        trivial = symmetric.TrivialSubgroup()
        assert all(h in (trivial, alternating, symmetric) for h in symmetric.NormalSubgroups()), n
        assert all(h in (trivial, alternating) for h in alternating.NormalSubgroups()), n
        print(f"n={n}: S_n and A_n have only the listed normal subgroups")


if __name__ == "__main__":
    print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
    check_normal_subgroups()
    check_homomorphisms()
    check_boundary_degrees()
