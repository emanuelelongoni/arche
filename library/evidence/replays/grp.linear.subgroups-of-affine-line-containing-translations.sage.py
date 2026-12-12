"""Exhaustive subgroup replay via Sage's GAP interface. Point x has label x+1."""
from sage.env import SAGE_VERSION
from sage.libs.gap.libgap import libgap as gap

check = gap.eval("""function(p)
    local X,f,m,t,T,G,L,K,U,a,b,c,h,D,d,e,B,M,N;
    X := [1..p];
    f := function(u,k) return PermList(List(X,i -> (u*(i-1)+k) mod p + 1)); end;
    m := g -> ((2^g)-(1^g)) mod p;
    t := f(1,1);
    T := Group(t);
    G := Group(Concatenation([t],List([1..p-1],u -> f(u,0))));
    if Size(G) <> p*(p-1) or Size(T) <> p then return fail; fi;
    L := AllSubgroups(G);
    B := [];
    D := DivisorsInt(p-1);
    for K in L do
        U := Set(Elements(K),m);
        a := IsSubgroup(K,T);
        b := Size(K) mod p = 0;
        c := IsTransitive(K,X);
        h := Elements(K) = Filtered(Elements(G),g -> m(g) in U);
        if a <> b or b <> c or c <> h then return fail; fi;
        if a then
            d := Size(K)/p;
            if not d in D or IsBound(B[d]) or not IsNormal(G,K) then return fail; fi;
            B[d] := K;
            if Elements(K) <> Filtered(Elements(G),g -> PowerModInt(m(g),d,p)=1)
                then return fail; fi;
            M := Stabilizer(K,1);
            if Elements(M) <> Set(U,u -> f(u,0)) or not IsCyclic(M) or Size(M) <> d
                or not IsNormal(K,T) or Size(Intersection(T,M)) <> 1
                or Set(List(Cartesian(Elements(T),Elements(M)),z -> z[1]*z[2]))
                   <> Elements(K) then return fail; fi;
            if IsPrimeInt(d) and (Size(K) <> p*d or IsAbelian(K)) then return fail; fi;
        fi;
    od;
    for d in D do
        if not IsBound(B[d]) then return fail; fi;
        for e in D do
            if IsSubgroup(B[e],B[d]) <> (e mod d = 0) then return fail; fi;
        od;
    od;
    if p in [5,7,11] then
        N := Normalizer(SymmetricGroup(p),T);
        if N <> G or Set(Filtered(AllSubgroups(N),K -> IsTransitive(K,X)))
            <> Set(List(D,d -> B[d])) then return fail; fi;
    fi;
    return [Length(L),List(D,d -> Size(B[d]))];
end""")

print(f"Sage {SAGE_VERSION}; GAP {gap.eval('GAPInfo.Version').sage()}")
for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    result = check(p)
    assert result != gap.fail, p
    total, orders = result.sage()
    extra = ", normaliser checked" if p in (5, 7, 11) else ""
    print(f"p={p}: {total} subgroups, transitive orders {orders}{extra}")
