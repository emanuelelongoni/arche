"""Finite permutation checks for the two affine translation theorems."""
from sage.all import libgap as gap
from sage.env import SAGE_VERSION

print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")

check = gap.eval("""function(n,q)
    local F,V,D,pos,perm,L,t,T,z,plus,subs,B,W,classes,C,H,A,tests,f,c,h,
          inv,normals,inside,nontrivial,mins,irr,count,large,fix;
    F := GF(q);
    V := AsList(F^n);
    D := [1..Length(V)];
    pos := v -> Position(V,v);
    perm := g -> PermList(List(V,v -> pos(g(v))));
    L := Group(List(GeneratorsOfGroup(GL(n,F)),m -> perm(v -> v*m)));
    t := List(V,b -> perm(v -> v+b));
    T := Group(t);
    z := pos(Zero(V[1]));
    if Size(T) <> Length(D) or not IsAbelian(T) then return fail; fi;

    # Finite, contains zero and closed under addition implies closed under inverses.
    plus := List(V,u -> List(V,v -> pos(u+v)));
    subs := [];
    for B in Combinations(Difference(D,[z])) do
        W := Union([z],B);
        if Length(D) mod Length(W) = 0 and
           ForAll(W,x -> ForAll(W,y -> plus[x][y] in W)) then Add(subs,W); fi;
    od;
    classes := ConjugacyClassesSubgroups(L);
    count := 0;
    large := 0;
    for C in classes do
        H := Representative(C);
        if n = 1 and Size(C) <> 1 then return fail; fi;
        A := Group(Concatenation(GeneratorsOfGroup(H),t));
        if Size(A) <> Size(T)*Size(H) or not IsNormal(A,T) then return fail; fi;
        tests := A;
        if Size(A) > 2000 then
            tests := GeneratorsOfGroup(A);
            large := large+1;
        fi;
        for f in tests do
            # GAP acts on the right. Remove f(0) after f, and apply f inverse first.
            h := f*t[z^f]^-1;
            if not h in H then return fail; fi;
            for c in D do
                if f^-1*t[c]*f <> t[c^h] then return fail; fi;
            od;
        od;
        fix := Filtered(D,x -> ForAll(GeneratorsOfGroup(H),g -> x^g = x));
        if Centralizer(A,T) <> T or Set(Centre(A)) <> Set(t{fix}) then return fail; fi;
        inv := Filtered(subs,U -> ForAll(GeneratorsOfGroup(H),g -> OnSets(U,g) = U));
        normals := NormalSubgroups(A);
        inside := Filtered(normals,N -> IsSubgroup(T,N));
        if Set(inside,N -> Set(N)) <> Set(inv,U -> Set(t{U})) then return fail; fi;
        nontrivial := Filtered(normals,N -> Size(N) > 1);
        if not ForAll(nontrivial,N -> Size(Intersection(N,T)) > 1) then return fail; fi;
        mins := Filtered(nontrivial,N -> not ForAny(nontrivial,
            M -> Size(M) < Size(N) and IsSubgroup(N,M)));
        irr := Set(inv) = Set([[z],D]);
        if (T in mins) <> irr then return fail; fi;
        if irr then
            if mins <> [T] or not ForAll(nontrivial,N -> IsSubgroup(N,T)) then return fail; fi;
            count := count+1;
        fi;
        if n = 2 and q = 2 and Size(H) = 1 and
           (A <> T or Length(mins) <> 3 or T in mins or
            not ForAll(mins,N -> Size(N) = 2)) then return fail; fi;
        if n = 1 and q = 2 and Size(Centre(A)) <> 2 then return fail; fi;
    od;
    return [Length(classes),count,large];
end""")

for n, q in [(1, i) for i in (2, 3, 4, 5, 7, 8, 9)] + [(2, 2), (2, 3), (3, 2), (2, 4)]:
    result = check(n, q)
    assert result != gap.fail, (n, q)
    cases, minimal, large = result.sage()
    print(f"GL_{n}({q}): {cases} subgroup classes, T minimal in {minimal}, "
          f"conjugation on generators only in {large}")
