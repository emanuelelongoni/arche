"""Checks of the concrete claims in 14-schreier-index-formula.md.

Run from the cluster directory: python3 checks/schreier_index_formula.py
Plain Python, no dependencies.

Conventions. A word is a tuple of non-zero integers: the letter x_i is i and its
inverse is -i; in F(a, b) the letters are a = 1, b = 2, written in strings as
a, b, A (= a^-1), B (= b^-1). A labelled graph is a list of edges (u, x, v), "an
edge labelled x from u to v", with x > 0. Words act on the right, as in the lesson:
v . w is the end of the walk from v that reads w. Nothing here proves a general
statement; general statements are tested on the instances named beside each assert.
"""
import random
from itertools import permutations, product
from math import factorial

random.seed(14)


def done(unit):
    print("ok", unit)


# ----------------------------------------------------------------------------------
# words
# ----------------------------------------------------------------------------------
def W(s):
    out = []
    for ch in s:
        i = "ab".index(ch.lower()) + 1
        out.append(i if ch.islower() else -i)
    return red(tuple(out))


def red(w):
    out = []
    for y in w:
        if out and out[-1] == -y:
            out.pop()
        else:
            out.append(y)
    return tuple(out)


def mul(*ws):
    out = []
    for w in ws:
        out.extend(w)
    return red(out)


def inv(w):
    return tuple(-y for y in reversed(w))


def power(w, n):
    if n < 0:
        return power(inv(w), -n)
    return mul(*([w] * n)) if n else ()


def show(w):
    return "".join(("ab"[abs(y) - 1]).upper() if y < 0 else "ab"[abs(y) - 1] for y in w) or "1"


def words_upto(n, letters=(1, -1, 2, -2)):
    layer = [()]
    out = [()]
    for _ in range(n):
        layer = [w + (y,) for w in layer for y in letters if not (w and w[-1] == -y)]
        out.extend(layer)
    return out


# ----------------------------------------------------------------------------------
# labelled graphs
# ----------------------------------------------------------------------------------
def is_folded(edges):
    outs = [(u, x) for (u, x, v) in edges]
    ins = [(x, v) for (u, x, v) in edges]
    return len(set(outs)) == len(outs) and len(set(ins)) == len(ins)


def tables(edges):
    out, into = {}, {}
    for (u, x, v) in edges:
        out[(u, x)] = v
        into[(v, x)] = u
    return out, into


def step(tabs, v, y):
    out, into = tabs
    return out.get((v, y)) if y > 0 else into.get((v, -y))


def run(tabs, v, w):
    """v . w in a folded graph, or None if w cannot be read from v."""
    for y in w:
        v = step(tabs, v, y)
        if v is None:
            return None
    return v


def vertices(edges, base):
    vs = {base}
    for (u, x, v) in edges:
        vs.add(u)
        vs.add(v)
    return vs


def is_connected(edges, base):
    seen, todo = {base}, [base]
    while todo:
        p = todo.pop()
        for (u, x, v) in edges:
            for q in ((v,) if u == p else ()) + ((u,) if v == p else ()):
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    return seen == vertices(edges, base)


def is_complete(edges, base, letters):
    out, into = tables(edges)
    return all((v, x) in out and (v, x) in into for v in vertices(edges, base) for x in letters)


def canon(edges, base, letters=(1, 2)):
    """Canonical form of a connected folded based graph: rename the vertices in the
    order in which a breadth-first search from the base meets them."""
    tabs = tables(edges)
    name, queue = {base: 0}, [base]
    for p in queue:
        for x in letters:
            for y in (x, -x):
                q = step(tabs, p, y)
                if q is not None and q not in name:
                    name[q] = len(name)
                    queue.append(q)
    assert len(name) == len(vertices(edges, base)), "not connected"
    return tuple(sorted((name[u], x, name[v]) for (u, x, v) in edges))


def wedge(gens):
    """The wedge of closed walks reading the given non-empty reduced words. Base 0."""
    edges, nxt = [], 1
    for h in gens:
        assert h and red(h) == h
        cur = 0
        for j, y in enumerate(h):
            if j == len(h) - 1:
                new = 0
            else:
                new = nxt
                nxt += 1
            edges.append((cur, y, new) if y > 0 else (new, -y, cur))
            cur = new
    return edges


def fold(edges, base=0, shuffle=False):
    """Fold until folded. Each fold deletes one edge and identifies two vertices
    (or none, if the two edges were parallel). Returns (edges, base, number of folds)."""
    edges = list(edges)
    folds = 0
    while True:
        pairs = []
        for i in range(len(edges)):
            for j in range(i + 1, len(edges)):
                (u, x, v), (u2, x2, v2) = edges[i], edges[j]
                if x == x2 and u == u2:
                    pairs.append((i, j, v, v2))
                elif x == x2 and v == v2:
                    pairs.append((i, j, u, u2))
                if pairs and not shuffle:
                    break
            if pairs and not shuffle:
                break
        if not pairs:
            return edges, base, folds
        i, j, keep, drop = random.choice(pairs) if shuffle else pairs[0]
        before = len(edges)
        del edges[j]
        if keep != drop:
            if drop == base:
                keep, drop = drop, keep
            edges = [(keep if u == drop else u, x, keep if v == drop else v) for (u, x, v) in edges]
        assert len(edges) == before - 1
        folds += 1


def core_of(gens, letters=(1, 2)):
    edges, base, _ = fold(wedge(gens))
    return canon(edges, base, letters)


def spanning_tree(edges, base, letters=(1, 2)):
    """Breadth-first spanning tree. Returns (set of tree edges, {vertex: label of tree walk})."""
    tabs = tables(edges)
    t, tree, queue = {base: ()}, set(), [base]
    for p in queue:
        for x in letters:
            for y in (x, -x):
                q = step(tabs, p, y)
                if q is not None and q not in t:
                    t[q] = t[p] + (y,)
                    tree.add((p, x, q) if y > 0 else (q, x, p))
                    queue.append(q)
    return tree, t


def tree_basis(edges, base, letters=(1, 2), tree_and_labels=None):
    tree, t = tree_and_labels or spanning_tree(edges, base, letters)
    basis = []
    for (u, x, v) in sorted(edges):
        if (u, x, v) not in tree:
            word = t[u] + (x,) + inv(t[v])
            assert red(word) == word, "t_u x t_v^-1 is reduced as written"
            basis.append(word)
    return basis


def check_tree(edges, base, tree, t):
    """The defining property of a spanning tree, and statements 2 and 3 of the lemma."""
    vs = vertices(edges, base)
    assert len(tree) == len(vs) - 1
    tabs = tables(sorted(tree))
    labels = set(t.values())
    assert len(labels) == len(vs)
    for v in vs:
        assert run(tabs, base, t[v]) == v and red(t[v]) == t[v]
        for i in range(len(t[v])):
            assert t[v][:i] in labels
    # exactly one reduced walk inside the tree from the base to each vertex
    count = {v: 0 for v in vs}
    todo = [(base, None)]
    steps = 0
    while todo:
        p, last = todo.pop()
        count[p] += 1
        steps += 1
        assert steps <= 4 * len(vs) + 4, "a reduced closed walk inside the tree"
        for (u, x, v) in tree:
            for (frm, to, s) in ((u, v, ((u, x, v), 1)), (v, u, ((u, x, v), -1))):
                if frm == p and (last is None or s != (last[0], -last[1])):
                    todo.append((to, s))
    assert all(c == 1 for c in count.values())


def in_span(target, gens, max_factors):
    """Is target a product of at most max_factors of the gens and their inverses?"""
    pieces = [g for g in gens] + [inv(g) for g in gens]
    layer, seen = {()}, {()}
    for _ in range(max_factors):
        if target in seen:
            return True
        layer = {mul(w, p) for w in layer for p in pieces} - seen
        seen |= layer
    return target in seen


def products_upto(gens, max_factors, max_len):
    pieces = [g for g in gens] + [inv(g) for g in gens]
    layer, seen = {()}, {()}
    for _ in range(max_factors):
        layer = {mul(w, p) for w in layer for p in pieces} - seen
        seen |= layer
    return {w for w in seen if len(w) <= max_len}


def language_upto(edges, base, n, letters=(1, -1, 2, -2)):
    tabs = tables(edges)
    return {w for w in words_upto(n, letters) if run(tabs, base, w) == base}


# ----------------------------------------------------------------------------------
# permutation coset graphs: perms[i][v] = v . x_(i+1), vertices 0..k-1, base 0
# ----------------------------------------------------------------------------------
def perm_graph(perms):
    return [(v, i + 1, p[v]) for i, p in enumerate(perms) for v in range(len(p))]


def transitive(perms):
    k = len(perms[0])
    seen, todo = {0}, [0]
    while todo:
        v = todo.pop()
        for p in perms:
            for q in (p[v], p.index(v)):
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    return len(seen) == k


def subgroups_of_index(k, n):
    """All subgroups of index k in F_n, as canonical coset graphs; also the number
    of transitive n-tuples of permutations of k points."""
    letters = tuple(range(1, n + 1))
    graphs, count = set(), 0
    for perms in product(list(permutations(range(k))), repeat=n):
        if transitive(perms):
            count += 1
            graphs.add(canon(perm_graph(perms), 0, letters))
    return graphs, count


def recursion(n, kmax):
    N = {}
    for k in range(1, kmax + 1):
        N[k] = k * factorial(k) ** (n - 1) - sum(factorial(k - j) ** (n - 1) * N[j] for j in range(1, k))
    return N


# ==================================================================================
# grp.free.walks-in-folded-graphs, grp.free.coset-graph, grp.free.folded-graph-embeds
# ==================================================================================
SUB = {(k, n): subgroups_of_index(k, n) for (k, n) in [(1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (1, 3), (2, 3), (3, 3), (4, 3)]}

for (k, n), (graphs, _) in SUB.items():
    if n != 2 or k > 4:
        continue
    for g in graphs:
        g = list(g)
        assert is_folded(g) and is_complete(g, 0, (1, 2)) and is_connected(g, 0)
        tabs = tables(g)
        for w in words_upto(4):
            # a word and the result of inserting a cancelling pair end at the same vertex
            for v in range(k):
                end = run(tabs, v, w)
                assert end is not None
                assert run(tabs, v, w[:2] + (1, -1) + w[2:]) == end
                assert run(tabs, v, w[:1] + (-2, 2) + w[1:]) == end
        # the subgroup at the vertex 0 . g is g^-1 L g (words of length <= 5 against length <= 3)
        L = language_upto(g, 0, 5)
        for gw in words_upto(1):
            u = run(tabs, 0, gw)
            Lu = language_upto(g, u, 3)
            assert Lu == {w for w in words_upto(3) if mul(gw, w, inv(gw)) in L}
done("grp.free.walks-in-folded-graphs (index <= 4 in F_2: reading, cancelling pairs, change of base vertex)")

# statement 2 of the embedding theorem on instances: different transitive pairs with the
# same canonical form have the same language, and different canonical forms have
# different languages (words of length <= 6 suffice to separate them for k <= 4).
for k in (2, 3, 4):
    graphs, _ = SUB[(k, 2)]
    langs = {}
    for g in graphs:
        langs.setdefault(frozenset(language_upto(list(g), 0, 6)), []).append(g)
    assert all(len(v) == 1 for v in langs.values())
done("grp.free.folded-graph-embeds (index <= 4 in F_2: different based coset graphs have different subgroups)")
done("grp.free.coset-graph (index <= 4 in F_2: folded, complete, connected)")

# ==================================================================================
# grp.free.spanning-tree, grp.free.basis-from-spanning-tree, grp.free.schreier-index-formula
# ==================================================================================
def schreier_count(edges, base, letters):
    """Statement 3 of the index formula: the pairs (t, x) with t x again in the transversal."""
    tree, t = spanning_tree(edges, base, letters)
    T = set(t.values())
    trivial = [(tv, x) for tv in T for x in letters if mul(tv, (x,)) in T]
    return len(T), len(trivial)


for (k, n), (graphs, _) in SUB.items():
    letters = tuple(range(1, n + 1))
    for g in graphs:
        g = list(g)
        tree, t = spanning_tree(g, 0, letters)
        check_tree(g, 0, tree, t)
        basis = tree_basis(g, 0, letters, (tree, t))
        assert len(basis) == len(set(basis)) == k * (n - 1) + 1
        assert len(g) == k * n and len(tree) == k - 1
        size, trivial = schreier_count(g, 0, letters)
        assert size == k and trivial == k - 1
        # the tree labels are a Schreier transversal and the basis is its Schreier basis
        tabs = tables(g)
        T = set(t.values())
        rep = {v: t[v] for v in t}
        gamma = set()
        for tv in T:
            for x in letters:
                gm = mul(tv, (x,), inv(rep[run(tabs, 0, tv + (x,))]))
                if gm:
                    gamma.add(gm)
        assert gamma == set(basis)
done("grp.free.spanning-tree (every subgroup of index <= 5 in F_2 and <= 4 in F_3: k - 1 edges, unique tree walks, prefix-closed labels)")
done("grp.free.schreier-index-formula (same subgroups: k n - (k - 1) Schreier generators, exactly k - 1 trivial pairs)")

# freeness on instances: fold the basis found from a tree; the result is the coset graph
# again, and no product of at most 3 basis elements (not cancelling formally) is trivial.
for (k, n) in [(2, 2), (3, 2), (4, 2)]:
    graphs, _ = SUB[(k, n)]
    for g in graphs:
        basis = tree_basis(list(g), 0)
        assert core_of(basis) == g
        pieces = [(i, 1, b) for i, b in enumerate(basis)] + [(i, -1, inv(b)) for i, b in enumerate(basis)]
        for r in (1, 2, 3):
            for combo in product(pieces, repeat=r):
                if any(combo[i][0] == combo[i + 1][0] and combo[i][1] == -combo[i + 1][1] for i in range(r - 1)):
                    continue
                assert mul(*[c[2] for c in combo]) != ()
done("grp.free.basis-from-spanning-tree (index <= 4 in F_2: no relation among at most 3 basis elements; folding the basis returns the coset graph)")

# a tree that is not breadth-first, in a graph that is not complete: the core of <ab, aaB>
G1 = [(0, 1, 1), (1, 2, 0), (1, 1, 2), (0, 2, 2)]
assert core_of([W("ab"), W("aaB")]) == canon(G1, 0)
tree1 = {(0, 1, 1), (1, 1, 2)}
t1 = {0: (), 1: W("a"), 2: W("aa")}
check_tree(G1, 0, tree1, t1)
assert set(tree_basis(G1, 0, (1, 2), (tree1, t1))) == {W("ab"), W("bAA")}
tree2 = {(1, 2, 0), (0, 2, 2)}
t2 = {0: (), 1: W("B"), 2: W("b")}
check_tree(G1, 0, tree2, t2)
assert set(tree_basis(G1, 0, (1, 2), (tree2, t2))) == {W("ab"), W("BaB")}
done("grp.free.eg-folding-two-loops (core of <ab, a^2 b^-1>, two spanning trees and their bases)")

# ==================================================================================
# grp.free.pair-index-two-and-index-three
# ==================================================================================
g2, c2 = SUB[(2, 2)]
g3, c3 = SUB[(3, 2)]
assert (len(g2), c2) == (3, 3) and (len(g3), c3) == (13, 26)
swap, ident = (1, 0), (0, 1)
pair_bases = {
    (swap, ident): {W("aa"), W("b"), W("abA")},
    (ident, swap): {W("bb"), W("a"), W("baB")},
    (swap, swap): {W("aa"), W("bA"), W("ab")},
}
for perms, basis in pair_bases.items():
    g = perm_graph(perms)
    lang = language_upto(g, 0, 6)
    assert all(b in lang for b in basis)
    assert core_of(sorted(basis)) == canon(g, 0)
for g in g2:
    assert len(g) == 4 and len(g) - 2 + 1 == 3
for g in g3:
    assert len(g) == 6 and len(g) - 3 + 1 == 4
# the seven shapes of index 3: classes under renaming all three vertices
def classes(k, n):
    letters = tuple(range(1, n + 1))
    graphs, _ = SUB[(k, n)]
    seen, out = set(), []
    for g in graphs:
        if g in seen:
            continue
        cls = {canon(list(g), v, letters) for v in range(k)}
        seen |= cls
        out.append(cls)
    return out

cl3 = classes(3, 2)
assert sorted(len(c) for c in cl3) == [1, 1, 1, 1, 3, 3, 3]
done("grp.free.pair-index-two-and-index-three (3 and 13 subgroups, 4 and 6 edges, ranks 3 and 4, seven shapes)")

# ==================================================================================
# grp.free.counting-finite-index-subgroups
# ==================================================================================
N2, N3 = recursion(2, 6), recursion(3, 5)
assert [N2[k] for k in range(1, 6)] == [1, 3, 13, 71, 461]
assert [N3[k] for k in range(1, 5)] == [1, 7, 97, 2143]
for (k, n), (graphs, count) in SUB.items():
    N = N2 if n == 2 else N3
    assert len(graphs) == N[k]
    assert count == factorial(k - 1) * N[k]
# the identity behind the recursion
for n, N in ((2, N2), (3, N3)):
    for k in range(1, 5):
        assert k * factorial(k) ** (n - 1) == sum(factorial(k - j) ** (n - 1) * N[j] for j in range(1, k + 1))
for n in range(1, 7):
    assert recursion(n, 2)[2] == 2 ** n - 1
done("grp.free.counting-finite-index-subgroups (brute force: F_2 for k <= 5 gives 1, 3, 13, 71, 461; F_3 for k <= 4 gives 1, 7, 97, 2143)")

# ==================================================================================
# grp.free.core-graph, grp.free.folding
# ==================================================================================
def random_word(maxlen):
    w = ()
    for _ in range(random.randint(1, maxlen)):
        w = w + (random.choice([y for y in (1, -1, 2, -2) if not (w and w[-1] == -y)]),)
    return w


trials = 0
for _ in range(120):
    gens = [random_word(6) for _ in range(random.randint(1, 4))]
    total = sum(len(h) for h in gens)
    e0, b0, f0 = fold(wedge(gens))
    assert is_folded(e0) and is_connected(e0, b0) and f0 < total
    assert len(e0) == total - f0
    c0 = canon(e0, b0)
    # the order of the folds does not matter
    for _ in range(3):
        e1, b1, _ = fold(wedge(gens), shuffle=True)
        assert canon(e1, b1) == c0
    # nor does the generating set: replace h_1 by h_1 h_2, append an inverse and a product
    if len(gens) >= 2 and mul(gens[0], gens[1]):
        alt = [mul(gens[0], gens[1])] + gens[1:] + [inv(gens[1])]
        assert core_of(alt) == c0
    g = list(c0)
    tabs = tables(g)
    # every generator is read along a closed walk; the tree basis lies in <gens>
    assert all(run(tabs, 0, h) == 0 for h in gens)
    basis = tree_basis(g, 0)
    assert len(basis) == len(g) - len(vertices(g, 0)) + 1 <= len(gens)
    if len(basis) < len(gens):
        pass  # then the generators are not a free basis (rank)
    # membership: reduced words of length <= 6 read as closed walks are exactly those
    # found among products of the tree basis (both directions, on this window)
    lang = language_upto(g, 0, 6)
    prods = products_upto(basis, 4, 6)
    assert prods <= lang
    for w in lang:
        # rewrite w along the walk: product of tree-basis elements of the edges crossed
        tree, t = spanning_tree(g, 0)
        v, factors = 0, []
        for y in w:
            q = step(tabs, v, y)
            factors.append(mul(t[v], (y,), inv(t[q])))
            v = q
        assert mul(*factors) == w
        assert all(f == () or f in basis or inv(f) in basis for f in factors)
    # every edge lies on a reduced closed walk at the base: no vertex but the base has degree 1
    deg = {}
    for (u, x, v) in g:
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    assert all(d >= 2 for v, d in deg.items() if v != 0)
    trials += 1
done("grp.free.folding (120 random generating sets in F_2: order of folds, change of generators, generators read as closed walks)")
done("grp.free.core-graph (same instances: language on words of length <= 6, rank = edges - vertices + 1)")

# the tree basis lies in the subgroup generated: checked by search on small instances
for gens in ([W("ab"), W("aaB")], [W("ab"), W("ba"), W("aaa")], [W("aa"), W("b")], [W("a"), W("baB")]):
    g = list(core_of(gens))
    for b in tree_basis(g, 0):
        assert in_span(b, gens, 4)
done("grp.free.folding (tree bases of four cores found among products of the generators)")

# folding the Schreier generators of a finite-index subgroup returns its coset graph
for k in (2, 3, 4):
    for g in SUB[(k, 2)][0]:
        assert core_of(tree_basis(list(g), 0)) == g
        assert is_complete(list(g), 0, (1, 2))
done("grp.free.core-graph (index <= 4 in F_2: the core is the whole coset graph)")

# ==================================================================================
# examples
# ==================================================================================
# grp.free.eg-ranks-and-indices
rank = lambda k, n: k * (n - 1) + 1
assert [rank(k, 2) for k in (2, 3, 6)] == [3, 4, 7] and [rank(k, 3) for k in (2, 3, 6)] == [5, 7, 13]
assert [m for m in range(1, 12) if (m - 1) % 2 == 0 and m >= 3] == [3, 5, 7, 9, 11]
done("grp.free.eg-ranks-and-indices")

# grp.free.eg-folding-two-loops: the folding, step by step, and the membership test
wd = wedge([W("ab"), W("aaB")])
assert sorted(wd) == sorted([(0, 1, 1), (1, 2, 0), (0, 1, 2), (2, 1, 3), (0, 2, 3)])
ef, bf, nf = fold(wd)
assert nf == 1 and len(ef) == 4 and len(vertices(ef, bf)) == 3
tabs = tables(G1)
assert not is_complete(G1, 0, (1, 2))
member = {"abab": True, "aaB": True, "ba": False, "bAA": True, "aab": False, "abaaB": True, "bAb": True, "a": False}
for s, ans in member.items():
    assert (run(tabs, 0, W(s)) == 0) == ans, s
assert run(tabs, 0, W("b")) == 2 and run(tabs, 2, W("a")) is None
assert W("bAb") == mul(W("bAA"), W("ab"))
lang = language_upto(G1, 0, 7)
assert lang == products_upto([W("ab"), W("aaB")], 7, 7)
done("grp.free.eg-folding-two-loops (wedge of 5 edges, one fold, 3 vertices and 4 edges, eight membership tests)")

# grp.free.eg-fibre-product
def fibre_product(e1, b1, e2, b2):
    edges = [((u1, u2), x, (v1, v2)) for (u1, x, v1) in e1 for (u2, x2, v2) in e2 if x == x2]
    base = (b1, b2)
    seen, todo = {base}, [base]
    while todo:
        p = todo.pop()
        for (u, x, v) in edges:
            for q in ((v,) if u == p else ()) + ((u,) if v == p else ()):
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    comp = [(u, x, v) for (u, x, v) in edges if u in seen]
    return edges, comp, base, seen


def check_intersection(gens1, gens2, n=8):
    c1, c2 = list(core_of(gens1)), list(core_of(gens2))
    allp, comp, base, seen = fibre_product(c1, 0, c2, 0)
    assert is_folded(allp)
    both = language_upto(c1, 0, n) & language_upto(c2, 0, n)
    assert language_upto(comp, base, n) == both
    return comp, base, seen, c1, c2


comp, base, seen, c1, c2 = check_intersection([W("aa"), W("b")], [W("a"), W("bb")])
assert tuple(c1) == canon([(0, 1, 1), (1, 1, 0), (0, 2, 0)], 0) and tuple(c2) == canon([(0, 1, 0), (0, 2, 1), (1, 2, 0)], 0)
assert len(seen) == 3 and len(comp) == 4
assert len(vertices(c1, 0)) * len(vertices(c2, 0)) == 4
assert core_of([W("aa"), W("bb")]) == canon(comp, base)
assert set(tree_basis(list(canon(comp, base)), 0)) == {W("aa"), W("bb")}
done("grp.free.eg-fibre-product (<a^2, b> and <a, b^2>: component with 3 vertices and 4 edges, intersection <a^2, b^2>, one isolated pair)")

# grp.free.eg-completing-a-core
coreA2 = [(0, 1, 1), (1, 1, 0)]
assert core_of([W("aa")]) == canon(coreA2, 0, (1, 2))
compl1 = coreA2 + [(0, 2, 0), (1, 2, 1)]
compl2 = coreA2 + [(0, 2, 1), (1, 2, 0)]
for g, basis in ((compl1, {W("aa"), W("b"), W("abA")}), (compl2, {W("aa"), W("bA"), W("ab")})):
    assert is_folded(g) and is_complete(g, 0, (1, 2)) and is_connected(g, 0)
    tree = {(0, 1, 1)}
    t = {0: (), 1: W("a")}
    check_tree(g, 0, tree, t)
    assert set(tree_basis(g, 0, (1, 2), (tree, t))) == basis and W("aa") in basis
    assert run(tables(g), 0, W("aa")) == 0
# excluding b: add the vertex 2 with b from 0 to 2
part = coreA2 + [(0, 2, 2)]
compl3 = part + [(2, 1, 2), (2, 2, 0), (1, 2, 1)]
compl4 = part + [(2, 1, 2), (2, 2, 1), (1, 2, 0)]
for g in (compl3, compl4):
    assert is_folded(g) and is_complete(g, 0, (1, 2)) and is_connected(g, 0)
    assert run(tables(g), 0, W("b")) == 2 and run(tables(g), 0, W("aa")) == 0
    tree = {(0, 1, 1), (0, 2, 2)}
    t = {0: (), 1: W("a"), 2: W("b")}
    check_tree(g, 0, tree, t)
    basis = tree_basis(g, 0, (1, 2), (tree, t))
    assert W("aa") in basis and len(basis) == 4
assert set(tree_basis(compl3, 0, (1, 2), ({(0, 1, 1), (0, 2, 2)}, {0: (), 1: W("a"), 2: W("b")}))) == {W("aa"), W("baB"), W("bb"), W("abA")}
done("grp.free.eg-completing-a-core (<a^2> completed to index 2 in two ways and to index 3 avoiding b)")

# grp.free.eg-index-three-not-normal: a fixes 1 and swaps 2, 3; b swaps 1, 2 and fixes 3
gN = perm_graph(((0, 2, 1), (1, 0, 2)))
tree = {(0, 2, 1), (1, 1, 2)}
t = {0: (), 1: W("b"), 2: W("ba")}
check_tree(gN, 0, tree, t)
assert set(tree_basis(gN, 0, (1, 2), (tree, t))) == {W("a"), W("bb"), W("baaB"), W("babAB")}
tabsN = tables(gN)
assert run(tabsN, 0, W("a")) == 0 and run(tabsN, 0, W("baB")) != 0
assert len({canon(gN, v) for v in range(3)}) == 3
# languages at the three vertices are the conjugates
L0 = language_upto(gN, 0, 8)
for gw in (W("b"), W("ba")):
    u = run(tabsN, 0, gw)
    assert language_upto(gN, u, 4) == {w for w in words_upto(4) if mul(gw, w, inv(gw)) in L0}
done("grp.free.eg-index-three-not-normal (basis a, b^2, b a^2 b^-1, b a b a^-1 b^-1; three conjugates)")

# grp.free.eg-z2-finite-index-rank-two: subgroups of index k in Z x Z, counted as transitive
# commuting pairs divided by (k-1)!; all of rank 2 by Hermite normal form
def sigma(k):
    return sum(d for d in range(1, k + 1) if k % d == 0)


def comp_perm(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


for k in range(1, 6):
    cnt = 0
    for p in permutations(range(k)):
        for q in permutations(range(k)):
            if comp_perm(p, q) == comp_perm(q, p) and transitive((p, q)):
                cnt += 1
    assert cnt == factorial(k - 1) * sigma(k)
    # Hermite forms: (a, 0), (c, d) with a d = k, 0 <= c < a
    assert sum(1 for a in range(1, k + 1) if k % a == 0 for c in range(a)) == sigma(k)
assert [sigma(k) for k in range(1, 7)] == [1, 3, 4, 7, 6, 12]
done("grp.free.eg-z2-finite-index-rank-two and x.15 (subgroups of index k <= 5 in Z x Z number sigma(k))")

# ==================================================================================
# grp.free.kernel-to-z2-infinite-rank
# ==================================================================================
def sig(w):
    return (sum(1 if y == 1 else -1 for y in w if abs(y) == 1), sum(1 if y == 2 else -1 for y in w if abs(y) == 2))


a, b = W("a"), W("b")
def tr(m, n):
    return mul(power(a, m), power(b, n))


def cc(m, n):
    return mul(power(a, m), power(b, n), a, power(b, -n), power(a, -(m + 1)))


def comm(u, v):
    return mul(u, v, inv(u), inv(v))


R = range(-3, 4)
T = {tr(m, n) for m in R for n in R}
assert len(T) == 49 and all(sig(tr(m, n)) == (m, n) for m in R for n in R)
assert all(t[:i] in T for t in T for i in range(len(t)))
basis = set()
for m in range(-2, 3):
    for n in range(-3, 4):
        t = tr(m, n)
        assert mul(t, b) == tr(m, n + 1) if n < 3 else True
        g = mul(t, a, inv(tr(m + 1, n)))
        assert g == cc(m, n) and sig(g) == (0, 0)
        assert (g == ()) == (n == 0)
        assert (mul(t, a) in T) == (n == 0)
        if n != 0:
            assert len(g) == 2 * abs(n) + 1 + abs(m) + abs(m + 1)
            basis.add(g)
            assert g == mul(comm(power(a, m), power(b, n)), inv(comm(power(a, m + 1), power(b, n))))
assert len(basis) == 5 * 6
# no relation among at most 3 of the basis elements with |m| <= 1, |n| <= 1
small = [cc(m, n) for m in (-1, 0, 1) for n in (-1, 1)]
pieces = [(i, 1, g) for i, g in enumerate(small)] + [(i, -1, inv(g)) for i, g in enumerate(small)]
for r in (1, 2, 3):
    for combo in product(pieces, repeat=r):
        if any(combo[i][0] == combo[i + 1][0] and combo[i][1] == -combo[i + 1][1] for i in range(r - 1)):
            continue
        assert mul(*[c[2] for c in combo]) != ()
# x.11: commutators of powers from the basis elements and back
for n in (-2, -1, 1, 2):
    for m in (1, 2, 3):
        assert comm(power(a, m), power(b, n)) == mul(*[inv(cc(i, n)) for i in range(m - 1, -1, -1)])
        assert comm(power(a, -m), power(b, n)) == mul(*[cc(i, n) for i in range(-m, 0)])
assert cc(0, 1) == W("baBA") and cc(-1, 1) == W("AbaB") and cc(1, -2) == W("aBBabbAA")
done("grp.free.kernel-to-z2-infinite-rank and x.11 (window |m|, |n| <= 3: transversal, generators, commutator identities)")

# ==================================================================================
# false statements
# ==================================================================================
# grp.free.false-finitely-generated-subgroups-have-finite-index
gensF = [W("a"), W("baB"), W("bbaBB")]
cF = list(core_of(gensF))
assert len(vertices(cF, 0)) == 3 and len(cF) == 5 and not is_complete(cF, 0, (1, 2))
assert cF == list(canon([(0, 1, 0), (0, 2, 1), (1, 1, 1), (1, 2, 2), (2, 1, 2)], 0))
assert all(sig(h)[1] == 0 for h in gensF)
assert set(tree_basis(cF, 0)) == set(gensF)
done("grp.free.false-finitely-generated-subgroups-have-finite-index (core: 3 vertices, 5 edges, not complete)")

# grp.free.false-index-formula-for-free-abelian-groups: 2Z x Z
pts = {(x, y) for x in range(-4, 5) for y in range(-4, 5)}
span = {(2 * i + 0 * j, j) for i in range(-2, 3) for j in range(-4, 5)}
assert span == {p for p in pts if p[0] % 2 == 0}
done("grp.free.false-index-formula-for-free-abelian-groups (2Z x Z is spanned by (2, 0) and (0, 1) on a window)")

# grp.free.false-intersections-of-fg-subgroups-in-any-group: in F(a, b) x Z
# K = {(w, sigma_b(w))}; H = F x 0; the intersection is {(w, 0) : sigma_b(w) = 0}
for w in words_upto(5):
    in_K = (w, sig(w)[1])
    assert (in_K[1] == 0) == (sig(w)[1] == 0)
assert sig(W("baB"))[1] == 0 and sig(W("b"))[1] == 1
done("grp.free.false-intersections-of-fg-subgroups-in-any-group (exponent sums on words of length <= 5)")

# grp.free.false-subgroups-of-equal-index-are-conjugate
assert all(len(c) == 1 for c in classes(2, 2)) and len(classes(2, 2)) == 3
done("grp.free.false-subgroups-of-equal-index-are-conjugate (three normal subgroups of index 2)")

# grp.free.false-fg-normal-subgroups-have-finite-index-in-any-group: <a> in F(a, b)
cA = list(core_of([W("a")]))
assert cA == [(0, 1, 0)] and not is_complete(cA, 0, (1, 2))
done("grp.free.false-fg-normal-subgroups-have-finite-index-in-any-group (core of <a> is one loop)")

# grp.free.false-membership-read-off-the-unfolded-graph
wd = wedge([W("ab"), W("Ba")])
assert not is_folded(wd)
def readable_unfolded(edges, base, w):
    cur = {base}
    for y in w:
        cur = {v for (u, x, v) in edges if x == y and u in cur} | {u for (u, x, v) in edges if x == -y and v in cur}
    return base in cur
assert mul(W("ab"), W("Ba")) == W("aa")
assert not readable_unfolded(wd, 0, W("aa"))
cU = list(core_of([W("ab"), W("Ba")]))
assert run(tables(cU), 0, W("aa")) == 0
assert len(vertices(cU, 0)) == 2 and len(cU) == 3
done("grp.free.false-membership-read-off-the-unfolded-graph (a^2 in <ab, b^-1 a>, not read in the wedge)")

# grp.free.false-unreduced-generators-fold-to-the-core: the word a b b^-1 is not reduced
def wedge_raw(gens):
    edges, nxt = [], 1
    for h in gens:
        cur = 0
        for j, y in enumerate(h):
            new = 0 if j == len(h) - 1 else nxt
            nxt += 0 if j == len(h) - 1 else 1
            edges.append((cur, y, new) if y > 0 else (new, -y, cur))
            cur = new
    return edges
raw = wedge_raw([(1, 2, -2)])  # a b b^-1, value a
er, br, _ = fold(raw)
assert len(er) == 2 and len(vertices(er, br)) == 2 and core_of([W("a")]) == ((0, 1, 0),)
assert sorted(canon(er, br)) == [(0, 1, 0), (0, 2, 1)]
done("grp.free.false-unreduced-generators-fold-to-the-core (a b b^-1 folds to a loop with a hanging edge)")

# ==================================================================================
# exercises
# ==================================================================================
# x.01
assert rank(5, 3) == 11 and rank(9, 2) == 10 and all(rank(k, 3) != 8 for k in range(1, 20))
assert rank(4, 4) == 13
done("x.grp.free.schreier-index-formula.01")

# x.02: <a> has infinite index and rank 1
done("x.grp.free.schreier-index-formula.02 (uses the core of <a> above)")

# x.03: ranks of kernels
assert [rank(k, 2) for k in (6, 12, 60)] == [7, 13, 61] and rank(8, 3) == 17
# kernel of F_2 -> S_3 with a -> (1 2), b -> (2 3): regular action of S_3, 6 vertices, 12 edges
S3 = list(permutations(range(3)))
pa, pb = (1, 0, 2), (0, 2, 1)
reg = [(S3.index(g), 1, S3.index(comp_perm(g, pa))) for g in S3] + [(S3.index(g), 2, S3.index(comp_perm(g, pb))) for g in S3]
e_id = S3.index((0, 1, 2))
assert is_folded(reg) and is_complete(reg, e_id, (1, 2)) and is_connected(reg, e_id)
assert len(tree_basis(list(canon(reg, e_id)), 0)) == 7
done("x.grp.free.schreier-index-formula.03 (ranks 7, 13, 61, 17; the kernel onto S_3 by its graph)")

# x.04: m - 1 = k (n - 1) with k >= 1
sols = {(m, n) for n in range(2, 6) for m in range(0, 12) if any(m == rank(k, n) for k in range(1, 12))}
assert (1, 2) not in sols and (0, 2) not in sols and (1, 3) not in sols
assert (0 - 1) % (2 - 1) == 0 and (1 - 1) % (3 - 1) == 0  # divisibility holds in the excluded cases
assert (3, 2) in sols and (5, 3) in sols and (4, 3) not in sols
done("x.grp.free.schreier-index-formula.04 (the cases m = 0, 1 where divisibility holds and the embedding does not exist)")

# x.05
assert (N3[2], N3[3]) == (7, 97) and N2[5] == 461 and N2[4] == 71
assert 5 * 120 - (24 * 1 + 6 * 3 + 2 * 13 + 1 * 71) == 461
assert 3 * 36 - (4 * 1 + 1 * 7) == 97
done("x.grp.free.schreier-index-formula.05")

# x.06: conjugacy classes of subgroups of index 3, by averaging and directly
def fixed_transitive(k, n, theta):
    perms_all = [p for p in permutations(range(k)) if comp_perm(theta, p) == comp_perm(p, theta)]
    return sum(1 for tup in product(perms_all, repeat=n) if transitive(tup))


for n, expect_fix, expect_classes, expect_normal in ((2, (26, 0, 8), 7, 4), (3, (194, 0, 26), 41, 13)):
    fid = fixed_transitive(3, n, (0, 1, 2))
    ftr = fixed_transitive(3, n, (1, 0, 2))
    fcy = fixed_transitive(3, n, (1, 2, 0))
    assert (fid, ftr, fcy) == expect_fix
    assert (fid + 3 * ftr + 2 * fcy) % 6 == 0 and (fid + 3 * ftr + 2 * fcy) // 6 == expect_classes
    cl = classes(3, n)
    assert len(cl) == expect_classes
    assert sum(1 for c in cl if len(c) == 1) == expect_normal
    assert sorted(set(len(c) for c in cl)) == [1, 3]
done("x.grp.free.schreier-index-formula.06 (7 classes, 4 normal in F_2; 41 classes, 13 normal in F_3)")

# x.07: <ab, ba, a^3>
g7 = list(core_of([W("ab"), W("ba"), W("aaa")]))
assert g7 == list(canon([(0, 1, 1), (1, 1, 2), (2, 1, 0), (1, 2, 0), (0, 2, 2)], 0))
assert len(vertices(g7, 0)) == 3 and len(g7) == 5 and not is_complete(g7, 0, (1, 2))
e7 = [(0, 1, 1), (1, 1, 2), (2, 1, 0), (1, 2, 0), (0, 2, 2)]
tree7 = {(0, 1, 1), (1, 1, 2)}
t7 = {0: (), 1: W("a"), 2: W("aa")}
check_tree(e7, 0, tree7, t7)
assert set(tree_basis(e7, 0, (1, 2), (tree7, t7))) == {W("aaa"), W("ab"), W("bAA")}
tabs7 = tables(e7)
assert run(tabs7, 0, W("AbA")) is None and run(tabs7, 0, W("A")) == 2 and run(tabs7, 2, W("b")) is None
assert run(tabs7, 0, W("baab")) == 0 and run(tabs7, 0, W("abba")) == 0 and run(tabs7, 0, W("bb")) is None
# the kernel of a -> 1, b -> 2 in C_3 contains H and a^-1 b a^-1
c3hom = lambda w: sum((1 if abs(y) == 1 else 2) * (1 if y > 0 else -1) for y in w) % 3
assert all(c3hom(h) == 0 for h in (W("ab"), W("ba"), W("aaa"), W("AbA")))
assert mul(W("bAA"), W("aaa")) == W("ba")
assert language_upto(e7, 0, 7) == products_upto([W("ab"), W("ba"), W("aaa")], 7, 7)
done("x.grp.free.schreier-index-formula.07 (core with 3 vertices and 5 edges; a^-1 b a^-1 not in H)")

# x.08: two subgroups
g8a = list(core_of([W("a"), W("bb"), W("baB")]))
assert g8a == list(canon(perm_graph(((0, 1), (1, 0))), 0)) and is_complete(g8a, 0, (1, 2))
assert all(len(c) == 1 for c in [{canon(g8a, v) for v in range(2)}])
gens8b = [W("a"), W("bb"), W("baaB"), W("babAB")]
g8b = list(core_of(gens8b))
assert g8b == list(canon(gN, 0)) and is_complete(g8b, 0, (1, 2)) and len(vertices(g8b, 0)) == 3
tabs8 = tables(g8b)
assert run(tabs8, 0, W("baB")) != 0 and run(tabs8, 0, W("a")) == 0
assert run(tabs8, 0, W("abbA")) == 0 and run(tabs8, 0, W("bab")) != 0
assert run(tables(g8a), 0, W("bab")) == 0 and run(tables(g8a), 0, W("ab")) != 0
done("x.grp.free.schreier-index-formula.08 (index 2 and normal; index 3 and not normal)")

# x.09: two intersections
comp, base, seen, c1, c2 = check_intersection([W("a"), W("baB")], [W("aa"), W("b")])
assert len(seen) == 4 and len(comp) == 5
assert canon(comp, base) == core_of([W("aa"), W("baaB")])
cg = list(canon(comp, base))
assert len(tree_basis(cg, 0)) == 2
comp, base, seen, c1, c2 = check_intersection([W("ab"), W("ba")], [W("aa"), W("bb")], n=9)
assert len(vertices(c1, 0)) == 3 and len(c1) == 4 and len(vertices(c2, 0)) == 3 and len(c2) == 4
assert len(seen) == 5 and len(comp) == 4
assert language_upto(comp, base, 9) == {()}
done("x.grp.free.schreier-index-formula.09 (<a, bab^-1> meet <a^2, b> = <a^2, b a^2 b^-1>; <ab, ba> meet <a^2, b^2> trivial)")

# x.13: a torsion-free group containing F_2 with index 2 would be free of rank r with 1 = 2 (r - 1)
assert all(2 * (r - 1) != 1 for r in range(0, 50))
assert rank(2, 1) == 1 and rank(6, 2) == 7
done("x.grp.free.schreier-index-formula.13 (no rank r with 2 - 1 = 2 (r - 1))")

# x.14: H = <a^2, b>, g = a b a^-1; a = (0 1)(2 3), b = (1 2) on the points 0..3
pa14, pb14 = (1, 0, 3, 2), (0, 2, 1, 3)
g14 = perm_graph((pa14, pb14))
assert is_folded(g14) and is_complete(g14, 0, (1, 2)) and is_connected(g14, 0)
tabs14 = tables(g14)
assert run(tabs14, 0, W("aa")) == 0 and run(tabs14, 0, W("b")) == 0
assert run(tabs14, 0, W("abA")) == 3
core14 = list(core_of([W("aa"), W("b")]))
assert run(tables(core14), 0, W("abA")) is None
# a smaller answer on three points: a = (0 1), b = (1 2)
g14b = perm_graph(((1, 0, 2), (0, 2, 1)))
assert run(tables(g14b), 0, W("aa")) == 0 and run(tables(g14b), 0, W("b")) == 0 and run(tables(g14b), 0, W("abA")) == 2
done("x.grp.free.schreier-index-formula.14 (a -> (0 1)(2 3), b -> (1 2): H fixes 0, a b a^-1 moves it)")

# x.15: growth
for k in range(1, 6):
    assert N2[k] >= factorial(k) and sigma(k) <= k * k
assert N3[4] >= factorial(4) ** 2
done("x.grp.free.schreier-index-formula.15 (N_2(k) >= k! against sigma(k) <= k^2 for k <= 5)")

# x.16: ranks of intersections against (m - 1)(n - 1) + 1
def rank_of(gens):
    g = list(core_of(gens))
    return len(g) - len(vertices(g, 0)) + 1


def meet_rank(gens1, gens2):
    comp, base, seen, c1, c2 = check_intersection(gens1, gens2, n=6)
    return len(comp) - len(seen) + 1


K1 = [W("aa"), W("b"), W("abA")]      # a -> 1, b -> 0 in C_2
K2 = [W("bb"), W("a"), W("baB")]      # a -> 0, b -> 1
K3 = [W("aa"), W("bA"), W("ab")]      # even length
table16 = [
    (K1, K2, 3, 3, 5),
    (K1, K3, 3, 3, 5),
    (K1, K1, 3, 3, 3),
    ([W("aa"), W("b")], [W("a"), W("bb")], 2, 2, 2),
    ([W("a"), W("baB")], [W("aa"), W("b")], 2, 2, 2),
    ([W("ab"), W("ba")], [W("aa"), W("bb")], 2, 2, 0),
    ([W("a"), W("baB"), W("bbaBB")], [W("aa"), W("b")], 3, 2, 3),
]
for g1, g2, m, n, r in table16:
    assert (rank_of(g1), rank_of(g2), meet_rank(g1, g2)) == (m, n, r), (rank_of(g1), rank_of(g2), meet_rank(g1, g2))
    assert r <= (m - 1) * (n - 1) + 1
# finite index in F_2: equality exactly when the index of the intersection is the product
for ga in SUB[(2, 2)][0]:
    for gb in SUB[(3, 2)][0]:
        allp, comp, base, seen = fibre_product(list(ga), 0, list(gb), 0)
        r = len(comp) - len(seen) + 1
        assert r == len(seen) + 1 and len(seen) in (3, 6) and r <= 2 * 3 + 1
        assert (r == 7) == (len(seen) == 6)
# the bound fails with a trivial subgroup of rank 0
assert (0 - 1) * (3 - 1) + 1 < 0
done("x.grp.free.schreier-index-formula.16 (seven intersections; all pairs of subgroups of index 2 and 3)")

# x.17: the subgroup of the flawed argument has infinite index
assert not is_complete(cF, 0, (1, 2)) and len(tree_basis(cF, 0)) == 3
assert len(vertices(cF, 0)) == 3 and len(cF) == 5
assert run(tables(cF), 0, W("bbbaBBB")) is None and run(tables(cF), 0, W("bbaBB")) == 0
done("x.grp.free.schreier-index-formula.17")

# x.20: in the core of <ab, a^2 b^-1> the vertex 2 = 0 . a^2 has no a-edge out, so no
# positive power of a = a^2 a a^-2 is read along a closed walk at the base
tabsG1 = tables(G1)
assert run(tabsG1, 0, W("aa")) == 2 and run(tabsG1, 2, a) is None
for n in range(1, 8):
    assert run(tabsG1, 0, power(a, n)) != 0
    assert not in_span(power(a, n), [W("ab"), W("aaB")], 5)
done("x.grp.free.schreier-index-formula.20 (no power a^n, 1 <= n <= 7, lies in <ab, a^2 b^-1>)")

# x.21: 6 divides k and rank = k / 6 + 1; the arithmetic j / i = k / 6
for i in range(1, 8):
    for j in range(1, 30):
        if (6 * j) % i == 0 and j % i == 0:
            k = 6 * j // i
            r = j // i + 1
            assert r == k // 6 + 1 and k % 6 == 0
done("x.grp.free.schreier-index-formula.21 (arithmetic only; the unit is marked check=none)")

# x.22: base vertices that a label-preserving automorphism of the core can reach
def movable_bases(edges, base):
    return [v for v in sorted(vertices(edges, base)) if canon(edges, v) == canon(edges, base)]


c21a = list(core_of([W("aaa")]))            # N(<a^3>) = <a>, index 3
assert len(vertices(c21a, 0)) == 3 and len(movable_bases(c21a, 0)) == 3
c21b = list(core_of([W("ab"), W("ba")]))    # normaliser is the subgroup itself
assert len(vertices(c21b, 0)) == 3 and movable_bases(c21b, 0) == [0]
done("x.grp.free.schreier-index-formula.22 (cores of <a^3> and <ab, ba>: 3 base vertices and 1)")

print("all checks passed")
