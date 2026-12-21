"""W26, W33, W34. Use composition of functions, not Sage's traversal order."""
from sage.all import SymmetricGroup, version
from itertools import product

print(version())
S = SymmetricGroup(3)
G = set(S)
e, t, u, v = S.one(), S('(1,2)'), S('(1,3)'), S('(2,3)')

def mul(a,b):
    return b*a

def conj(a,b):
    return mul(mul(a,b), ~a)

def pair(p,q):
    return (mul(p[0],q[0]), mul(p[1],q[1]))

for a,y in [(e,t),(u,v),(v,u)]:
    assert conj(a,t) == y
    assert {g for g in G if conj(g,t) == y} == {a,mul(a,t)}
assert {conj(g,t) for g in G} == {t,u,v} and conj(e,t) != e
print('W26 three fibres of size two')

for H,K in [({e,t},G), (G,{e,t}), (G,G)]:
    I = H & K
    abelian = all(mul(a,b) == mul(b,a) for a,b in product(I,repeat=2))
    for g in G:
        J = H & {conj(g,k) for k in K}
        F = {(h,k) for h,k in product(H,K) if mul(h,k) == g}
        def inner(x,p):
            return mul(p[0],~x),mul(x,p[1])
        def outer(a,p):
            return mul(a,p[0]),mul(p[1],conj(~g,~a))
        for p in F:
            inv = (~p[0],~p[1])
            for U in [{pair(inv,q) for q in F}, {pair(q,inv) for q in F}]:
                assert all(pair(a,b) in U for a,b in product(U,repeat=2)) == abelian
            assert J == {conj(p[0],x) for x in I}
            assert outer(e,p) == p
            assert len(F) == len(J) and {outer(a,p) for a in J} == F
            assert all(outer(mul(a,b),p) == outer(a,outer(b,p)) for a,b in product(J,repeat=2))
            assert all(outer(a,inner(x,p)) == inner(x,outer(a,p)) for a,x in product(J,I))
            for q in F:
                a = mul(q[0],~p[0])
                assert a in J and outer(a,p) == q and conj(~g,a) == mul(~q[1],p[1])
    print('W33 W34',len(H),len(K),len(I),abelian,len(G))
