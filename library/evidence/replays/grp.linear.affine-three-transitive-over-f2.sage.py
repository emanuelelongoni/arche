"""Use GAP permutations on row vectors, enumerating all maps except in dimension four."""

from sage.all import libgap as gap
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")

check = gap.eval("""function(n,q)
    local F,V,D,pos,perm,L,T,G,t,a,b,c,S,R,elts,plus,g,x,y,z,w;
    F := GF(q);
    V := AsList(F^n);
    D := [1..Length(V)];
    pos := v -> Position(V,v);
    perm := f -> PermList(List(V,v -> pos(f(v))));
    L := Group(List(GeneratorsOfGroup(GL(n,F)),m -> perm(v -> v*m)));
    T := Group(List(V,b -> perm(v -> v+b)));
    G := Group(Concatenation(GeneratorsOfGroup(L),GeneratorsOfGroup(T)));
    if Size(G) <> Size(T)*Size(L) then return fail; fi;
    t := Transitivity(G,D);
    a := pos(Zero(V[1]));
    if q <> 2 then
        if (t >= 3) <> (q = 3 and n = 1) then return fail; fi;
        if q = 4 then
            w := Z(4);
            b := pos([One(F)]);
            if Size(G) <> 12 or ForAny(G,g -> a^g = a and b^g = b
                and pos([w])^g = pos([w+One(F)])) then return fail; fi;
        fi;
        return [Size(G),t];
    fi;
    if Size(G) <> [24,1344,322560][n-1] or t < 3 or (t >= 4) <> (n=2)
        then return fail; fi;
    if n = 4 then
        elts := GeneratorsOfGroup(G);
    else
        elts := Elements(G);
        if Centralizer(G,T) <> T or MinimalNormalSubgroups(G) <> [T]
            or Size(Centre(G)) <> 1 then return fail; fi;
    fi;
    plus := List(V,u -> List(V,v -> pos(u+v)));
    for g in elts do
        for x in D do for y in D do for z in D do
            if plus[plus[x][y]][z]^g <> plus[plus[x^g][y^g]][z^g]
                then return fail; fi;
        od; od; od;
    od;
    if n = 3 then
        b := pos(IdentityMat(n,F)[1]);
        c := pos(IdentityMat(n,F)[2]);
        S := Stabilizer(G,[a,b,c],OnTuples);
        R := Difference(D,[a,b,c]);
        if Size(S) <> 4 or Set(Orbits(S,R),Length) <> [1,4]
            or Size(Orbit(S,plus[b][c])) <> 1 then return fail; fi;
    fi;
    return [Size(G),t];
end""")

for n, q in ([(i, 2) for i in (2, 3, 4)] + [(1, i) for i in (3, 4, 5, 7, 8, 9)] + [(2, 3)]):
    result = check(n, q)
    assert result != gap.fail, (n, q)
    order, degree = result.sage()
    note = ""
    if q == 2:
        note = ", sum identity on generators" if n == 4 else ", sum identity on all maps, C(T)=T, unique minimal normal T, trivial centre"
        if n == 3:
            note += ", triple stabiliser order 4, remaining orbits 1+4"
    if q == 4:
        note = ", no triple transporter fixing 0 and 1"
    print(f"AGL_{n}({q}) order {order}, transitivity {degree}{note}")
