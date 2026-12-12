"""Replay grp.pgroups.order-16-invariants and its proof on all nine normal forms."""
from itertools import combinations, product
from math import lcm
from sage.all import SymmetricGroup, libgap
from sage.version import version

print("Sage", version)
triples, ids = set(), set()


def check(name, sizes, multiply, square, relations, expected):
    elements = list(product(*map(range, sizes)))
    e = elements[0]
    assert len(elements) == 16
    table = {(x, y): multiply(*x, *y) for x in elements for y in elements}
    assert set(table.values()) == set(elements)

    def mul(x, y):
        return table[x, y]

    def power(x, n):
        y = e
        for _ in range(n):
            y = mul(y, x)
        return y

    for x, y, z in product(elements, repeat=3):
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
    orders = []
    for x in elements:
        assert mul(x, e) == mul(e, x) == x
        assert any(mul(x, y) == mul(y, x) == e for y in elements)
        assert mul(x, x) == square(*x)
        orders.append(next(n for n in range(1, 17) if power(x, n) == e))
    letters = [tuple(int(i == j) for j in range(len(sizes))) for i in range(len(sizes))]
    assert relations(mul, power, e, *letters)

    def generates(gens):
        seen, queue = {e}, [e]
        for x in queue:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return len(seen) == 16

    assert generates(letters)
    if name == "C4xC2_by_C2":
        assert generates([letters[0], letters[2]])
    counts = [sum(map(generates, combinations(elements, k))) for k in (1, 2, 3)]
    d = next(k for k, count in enumerate(counts, 1) if count)
    center = sum(all(mul(x, y) == mul(y, x) for y in elements) for x in elements)
    triple = d, orders.count(2), lcm(*orders)
    assert (*triple, center) == expected and center < 16
    triples.add(triple)
    sym = SymmetricGroup(16)
    regular = sym.subgroup([sym([1 + elements.index(mul(x, g)) for x in elements])
                            for g in elements])
    assert regular.order() == 16
    identifier = tuple(map(int, libgap.IdGroup(regular)))
    ids.add(identifier)
    print(f"{name}: (d,i,exp)={triple} |Z|={center} IdGroup={identifier}")


for name, rho, sigma, outside, row in [
    ("D8", -1, 0, lambda i: 0, (2, 9, 8, 2)),
    ("Q16", -1, 4, lambda i: 4, (2, 1, 8, 2)),
    ("SD16", 3, 0, lambda i: 4*(i % 2), (2, 5, 8, 2)),
    ("M16", 5, 0, lambda i: 6*i, (2, 3, 8, 4)),
]:
    check(name, (8, 2),
          lambda i,j,k,l: ((i + (rho*k + sigma*l if j else k)) % 8, j ^ l),
          lambda i,j: ((outside(i) if j else 2*i) % 8, 0),
          lambda m,p,e,a,b: p(a,8) == e and m(b,a) == m(p(a,rho % 8),b)
          and p(b,2) == p(a,sigma), row)

check("C4_by_C4", (4, 4),
      lambda i,j,k,l: ((i + (-1)**j*k) % 4, (j+l) % 4),
      lambda i,j: (0,2) if j % 2 else (2*i % 4,0),
      lambda m,p,e,a,b: p(a,4) == p(b,4) == e and m(b,a) == m(p(a,3),b),
      (2,3,4,4))
check("C4xC2_by_C2", (4, 2, 2),
      lambda i,j,k,r,s,t: ((i+r) % 4, (j+s+k*r) % 2, k ^ t),
      lambda i,j,k: (2*i % 4, k*i % 2, 0),
      lambda m,p,e,a,c,d: p(a,4) == p(c,2) == p(d,2) == e and m(c,a) == m(a,c)
      and m(c,d) == m(d,c) and m(m(d,a),d) == m(a,c), (2,7,4,4))

# Second coordinate group in normal form r^i s^j or A^i B^j, with B^2=A^2.
for name, twist, row in [("C2xD4", 0, (3,11,4,4)), ("C2xQ8", 2, (3,3,4,4))]:
    check(name, (2, 4, 2),
          lambda u,i,j,v,k,l: (u ^ v, (i + (-1)**j*k + twist*j*l) % 4, j ^ l),
          lambda u,i,j: (0, twist if j else 2*(i % 2), 0),
          lambda m,p,e,u,r,s: p(u,2) == p(r,4) == e and p(s,2) == p(r,twist)
          and m(s,r) == m(p(r,3),s) and m(u,r) == m(r,u) and m(u,s) == m(s,u), row)

check("C4_central_D4", (4, 2, 2),
      lambda k,m,n,l,r,s: ((k+l+2*n*r) % 4, m ^ r, n ^ s),
      lambda k,m,n: (2*((k+m*n) % 2), 0, 0),
      lambda m,p,e,w,x,y: p(w,4) == p(x,2) == p(y,2) == e and m(w,x) == m(x,w)
      and m(w,y) == m(y,w) and m(y,x) == m(p(w,2),m(x,y)), (3,7,4,4))
assert len(triples) == len(ids) == 9
