"""Finite Fitting-subgroup checks using GAP through SageMath."""

from itertools import chain

from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def fallback_groups():
    """Enumerate multisets of named factors, including singleton factors."""
    factors = [
        (f"C{n}", libgap.CyclicGroup(n)) for n in range(2, 201)
    ] + [
        (f"D{n}", libgap.DihedralGroup(2 * n)) for n in range(2, 101)
    ] + [
        ("Q8", libgap.QuaternionGroup(8)),
        ("A4", libgap.AlternatingGroup(4)),
        ("S4", libgap.SymmetricGroup(4)),
        ("SL(2,3)", libgap.SL(2, 3)),
        ("GL(2,3)", libgap.GL(2, 3)),
        ("Frobenius(20)", libgap.AGL(1, 5)),
        ("S3 wr C2", libgap.WreathProduct(libgap.SymmetricGroup(3),
                                        libgap.SymmetricGroup(2))),
        ("AGL(1,7)", libgap.AGL(1, 7)),
    ]
    factors = sorted((int(group.Size()), name, group) for name, group in factors)

    def products(start, order, names, product):
        for index in range(start, len(factors)):
            size, name, factor = factors[index]
            if order * size > 200:
                break
            combined = factor if product is None else libgap.DirectProduct(product, factor)
            parts = (*names, name)
            yield " x ".join(parts), combined
            yield from products(index, order * size, parts, combined)

    yield "1", libgap.CyclicGroup(1)
    yield from products(0, 1, (), None)
    yield "AGL(2,3)", libgap.AGL(2, 3)


check_group = libgap.eval(r"""
function(G, label)
    local solvable, F, C, Z, N, chief, i, projection, intersection, p, core,
          condition, aut, action, inner, phi, complements;
    solvable := IsSolvableGroup(G);
    F := FittingSubgroup(G);
    C := Centralizer(G, F);
    Z := Centre(F);
    if solvable and (not IsSubgroup(F, C) or C <> Z) then
        Error(label, ": fitting-self-centralising");
    fi;
    if Size(G) < 60 and not IsSubgroup(F, C) then
        Error(label, ": counterexample below order 60");
    fi;

    for N in MinimalNormalSubgroups(G) do
        if not IsSubgroup(Centralizer(G, N), F) or
           (Size(Intersection(N, F)) <> 1 and not IsSubgroup(Z, N)) then
            Error(label, ": minimal normal subgroup");
        fi;
    od;
    chief := ChiefSeries(G);
    intersection := G;
    for i in [1..Length(chief)-1] do
        projection := NaturalHomomorphismByNormalSubgroup(G, chief[i+1]);
        intersection := Intersection(intersection, PreImage(projection,
            Centralizer(Image(projection), Image(projection, chief[i]))));
    od;
    if intersection <> F then
        Error(label, ": chief centraliser intersection");
    fi;

    for p in Set(FactorsInt(Size(G))) do
        if p = 1 then continue; fi;
        core := PCore(G, p);
        condition := ForAll(NormalSubgroups(G), N -> Size(N) = 1 or Size(N) mod p = 0);
        if condition and F <> core then Error(label, ": p-core equality"); fi;
        if condition and solvable and not IsSubgroup(core, Centralizer(G, core)) then
            Error(label, ": p-core centraliser");
        fi;
        if solvable and condition <> (Size(F) = p ^ Valuation(Size(F), p)) then
            Error(label, ": p-core converse");
        fi;
    od;

    if solvable then
        aut := AutomorphismGroup(F);
        action := GroupHomomorphismByImages(G, aut, GeneratorsOfGroup(G),
            List(GeneratorsOfGroup(G), g -> ConjugatorAutomorphism(F, g)));
        inner := InnerAutomorphismsAutomorphismGroup(aut);
        if Kernel(action) <> Z or PreImage(action, inner) <> F or
           (Size(Z) * Size(aut)) mod Size(G) <> 0 or
           (Size(aut) / Size(inner)) mod Index(G, F) <> 0 then
            Error(label, ": conjugation kernel, inner preimage or divisibility");
        fi;
    fi;

    phi := FrattiniSubgroup(G);
    if Size(phi) = 1 then
        if not IsAbelian(F) then Error(label, ": Fitting subgroup is nonabelian"); fi;
        if solvable then
            if F <> Socle(G) or C <> F then Error(label, ": socle or centraliser"); fi;
            complements := ComplementClassesRepresentatives(G, F);
            if not IsList(complements) or not ForAny(complements,
                K -> Size(Intersection(F, K)) = 1 and Size(F) * Size(K) = Size(G)) then
                Error(label, ": no Fitting complement");
            fi;
        fi;
    fi;
    return solvable;
end
""")


def main():
    print(f"Sage {SAGE_VERSION}, GAP {libgap.eval('GAPInfo.Version').sage()}")
    small_available = bool(libgap.eval(
        'IsBoundGlobal("SmallGroupsAvailable") and ForAll([1..100], SmallGroupsAvailable)'
    ))
    if small_available:
        groups = (
            (f"SmallGroup({order},{index})", libgap.SmallGroup(order, index))
            for order in range(1, 101)
            for index in range(1, int(libgap.NrSmallGroups(order)) + 1)
        )
        scope = "Small Groups library available: all isomorphism types of order 1 through 100"
    else:
        groups = fallback_groups()
        scope = ("Small Groups library unavailable: named direct product presentations of "
                 "order at most 200, plus AGL(2,3) alone")
    a5 = libgap.AlternatingGroup(5)
    extra = [("A5", a5), ("S5", libgap.SymmetricGroup(5)), ("SL(2,5)", libgap.SL(2, 5))]
    count = solvable = below_60 = 0
    for label, group in chain(groups, extra):
        solvable += bool(check_group(group, label))
        count += 1
        below_60 += int(group.Size()) < 60
    print(f"{scope}; added A5, S5 and SL(2,5): {count} cases, {solvable} solvable")

    fitting_a5 = a5.FittingSubgroup()
    check(int(fitting_a5.Size()) == 1 and a5.Centralizer(fitting_a5) == a5, "A5 witness")
    for p in (2, 3, 5):
        check(all(int(n.Size()) == 1 or int(n.Size()) % p == 0
                  for n in a5.NormalSubgroups()), f"A5 condition for p={p}")
        core = a5.PCore(p)
        check(core == fitting_a5 and a5.Centralizer(core) == a5, f"A5 core for p={p}")
    print(f"fitting-self-centralising: all solvable cases; A5 witness; "
          f"no failure in {below_60} cases below order 60")
    print("fitting-centralises-chief-factors: all minimal normal subgroups and one chief series per case")

    c6 = libgap.CyclicGroup(6)
    core = c6.PCore(2)
    check(int(core.Size()) == 2 and c6.Centralizer(core) == c6
          and any(int(n.Size()) == 3 for n in c6.NormalSubgroups()), "C6 at p=2")
    print("p-core-self-centralising: all prime divisors per case; boundary cases A5 and C6")

    s4 = libgap.SymmetricGroup(4)
    f = s4.FittingSubgroup()
    aut = f.AutomorphismGroup()
    check(int(f.Size()) == 4 and libgap.IsomorphismGroups(f, libgap.AbelianGroup([2, 2]))
          != libgap.fail and int(f.Centre().Size()) == 4 and int(aut.Size()) == 6
          and int(s4.Size()) == int(f.Centre().Size()) * int(aut.Size()), "S4 bound")
    print("quotient-by-fitting-embeds: both preimage checks and divisibilities; S4 attains 24 = 4 x 6")

    stabilizer = s4.Stabilizer(4)
    check(int(s4.FrattiniSubgroup().Size()) == 1 and list(s4.MinimalNormalSubgroups()) == [f]
          and int(stabilizer.Size()) == 6 and int(f.Intersection(stabilizer).Size()) == 1
          and s4.Centralizer(f) == f and int(s4.Index(f)) == int(aut.Size()), "S4 Frattini example")
    q8 = libgap.QuaternionGroup(8)
    check(q8.FittingSubgroup() == q8 and not bool(q8.IsAbelian())
          and int(q8.FrattiniSubgroup().Size()) == 2
          and q8.Centralizer(q8) == q8.Centre() and int(q8.Centre().Size()) == 2, "Q8")
    c4 = libgap.CyclicGroup(4)
    check(c4.FittingSubgroup() == c4 and int(c4.Socle().Size()) == 2
          and int(c4.FrattiniSubgroup().Size()) == 2, "C4")
    print("fitting-of-frattini-free: abelian Fitting subgroup, solvable refinements, and S4, Q8 and C4")


if __name__ == "__main__":
    main()
