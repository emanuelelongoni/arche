"""Finite residue sets and explicit affine maps. No infinite order inference."""
from sage.all import Integers, version, ZZ

print(version())
R = Integers(12)
H = {2*x for x in R}
K = {3*x for x in R}
assert H & K == {R(0),R(6)}
for i,row in [(0,[0,3,6,9]),(2,[2,5,8,11]),(4,[1,4,7,10])]:
    assert {R(i)+k for k in K} == {R(i+6)+k for k in K} == set(map(R,row))
assert {h+k for h in H for k in K} == set(R)
print('W13',len(H),len(K),len(H&K),len(R))

R = Integers(30)
for a,b,expected in [(15,10,(2,3,15,10,1,6)),(5,3,(6,10,5,3,2,30))]:
    H,K = [{c*x for x in R} for c in (a,b)]
    P = {h+k for h in H for k in K}
    data = (len(H),len(K),30//len(H),30//len(K),len(H&K),len(P))
    assert data == expected
    assert data[2]*data[3]*len(P) == 30*(30//len(H&K))
    print('W17',data)

def compose(f,g):
    return f[0]*g[0], f[0]*g[1]+f[1]

e,s,t = (ZZ(1),0), (ZZ(-1),0), (ZZ(-1),1)
assert compose(s,s) == compose(t,t) == e
H,K = {e,s},{e,t}
P = {compose(h,k) for h in H for k in K}
u = compose(s,t)
assert H & K == {e} and P == {e,s,t,u}
assert u == (1,-1) and compose(u,u) == (1,-2) and compose(u,u) not in P
print('W18',len(P),u,compose(u,u))
