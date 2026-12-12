"""Enumerate additive subgroups by addition, independently of GAP primitivity and blocks."""

from sage.all import libgap as gap
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")

check = gap.eval("""function(n,q)
    local F,V,D,pos,perm,L,T,G,a,plus,subs,spaces,classes,C,H,stable,inv,prim,
          count,blocks,B,W,cosets,witness,images;
    F := GF(q);
    V := AsList(F^n);
    D := [1..Length(V)];
    pos := v -> Position(V,v);
    perm := f -> PermList(List(V,v -> pos(f(v))));
    L := Group(List(GeneratorsOfGroup(GL(n,F)),m -> perm(v -> v*m)));
    T := Group(List(V,b -> perm(v -> v+b)));

    a := pos(Zero(V[1]));
    plus := List(V,u -> List(V,v -> pos(u+v)));
    # A finite set containing zero and closed under addition contains all inverses.
    subs := [];
    for B in Combinations(Difference(D,[a])) do
        W := Union([a],B);
        if ForAll(W,x -> ForAll(W,y -> plus[x][y] in W)) then Add(subs,W); fi;
    od;
    spaces := Filtered(subs,W -> ForAll(F,c -> ForAll(W,x -> pos(c*V[x]) in W)));
    classes := ConjugacyClassesSubgroups(L);
    count := 0;
    witness := false;
    for C in classes do
        H := Representative(C);
        if n = 1 and Size(C) <> 1 then return fail; fi;
        G := Group(Concatenation(GeneratorsOfGroup(H),GeneratorsOfGroup(T)));
        if Size(G) <> Size(H)*Length(D) then return fail; fi;
        prim := IsPrimitive(G,D);
        stable := W -> ForAll(GeneratorsOfGroup(H),h -> OnSets(W,h) = W);
        inv := Set(Filtered(subs,stable));
        if prim <> (inv = Set([[a],D])) then return fail; fi;
        if prim then count := count+1; fi;
        if IsPrimeInt(q) and inv <> Set(Filtered(spaces,stable)) then return fail; fi;
        if Length(D) <= 9 then
            blocks := [];
            for B in Combinations(Difference(D,[a])) do
                W := Union([a],B);
                if Length(D) mod Length(W) = 0 then
                    images := Orbit(G,W,OnSets);
                    if ForAll(images,U -> U = W or IsEmpty(Intersection(W,U)))
                        then Add(blocks,W); fi;
                fi;
            od;
            if Set(blocks) <> inv then return fail; fi;
        fi;
        if n = 1 and ((q = 4 and Size(H) = 1) or (q = 9 and Size(H) = 2)) then
            W := Set(GF(Characteristic(F)),c -> pos([c]));
            cosets := Set(V,b -> Set(W,x -> pos(V[x]+b)));
            if q = 9 and not (perm(v -> -v) in H) then return fail; fi;
            if prim or Set(spaces) <> Set([[a],D]) or not W in inv or not W in blocks
                or Set(Orbit(G,W,OnSets)) <> cosets or Length(cosets) <> Characteristic(F)
                then return fail; fi;
            witness := true;
        fi;
    od;
    if n = 1 and q in [4,9] and not witness then return fail; fi;
    return [Length(classes),count,Length(subs),Length(spaces)];
end""")

for n, q in [(1, i) for i in (2, 3, 4, 5, 7, 8, 9)] + [(2, 2), (2, 3), (3, 2), (2, 4)]:
    result = check(n, q)
    assert result != gap.fail, (n, q)
    classes, primitive, subgroups, spaces = result.sage()
    print(f"GL_{n}({q}) H classes {classes}, primitive {primitive}, "
          f"additive subgroups {subgroups}, subspaces {spaces}, blocks checked: {q**n <= 9}")
