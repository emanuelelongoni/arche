"""Finite replay. Run from repository root with
mkdir -p build/dot_sage && DOT_SAGE=build/dot_sage timeout 900 sage -python library/evidence/replays/grp.free.coset-enumeration-correct.sage.py
Lower case denotes a generator and upper case its formal inverse.
"""
from random import Random
from sage.all import libgap as gap
from sage.version import version

print("Sage", version, flush=True)
print("GAP", gap.eval("GAPInfo.Version"), flush=True)


class Table:
    def __init__(self, X, R, Y):
        self.X, self.R, self.Y = X, R, Y
        self.letters = ''.join(x + x.upper() for x in X)
        self.rows, self.last, self.d = {1}, 1, {}

    def add(self, x, a, y):
        assert (x, a) not in self.d and (y, a.swapcase()) not in self.d
        self.d[x, a], self.d[y, a.swapcase()] = y, x

    def define(self, x, a):
        assert x in self.rows and a in self.letters
        self.last += 1
        self.rows.add(self.last)
        self.add(x, a, self.last)

    def scan(self, x, w):
        assert x in self.rows
        i, j, u, v = 0, len(w), x, x
        while i < len(w) and (u, w[i]) in self.d:
            u = self.d[u, w[i]]
            i += 1
        while j > i and (v, w[j-1].swapcase()) in self.d:
            j -= 1
            v = self.d[v, w[j].swapcase()]
        if i == j:
            kind = 'closes' if u == v else 'coincidence'
        else:
            kind = 'deduction' if j == i + 1 else 'incomplete'
        return kind, i, j, u, v

    def merge(self, u, v):
        # Only join forced pairs. At a fixed point all images agree (C).
        p = {x: x for x in self.rows}
        while True:
            lo, hi = sorted((p[u], p[v]))
            assert lo < hi
            p = {x: lo if y == hi else y for x, y in p.items()}
            d = {}
            for (x, a), y in self.d.items():
                u = d.setdefault((p[x], a), p[y])
                v = p[y]
                if u != v:
                    break
            else:
                self.rows, self.d = set(p.values()), d
                return

    def step(self, x, w):
        assert w in self.R or (x == 1 and w in self.Y)
        result = self.scan(x, w)
        kind, i, j, u, v = result
        if kind == 'deduction':
            self.add(u, w[i], v)
        elif kind == 'coincidence':
            self.merge(u, v)
        return result

    def complete(self):
        return len(self.d) == len(self.rows) * len(self.letters)

    def closed(self):
        return (self.complete() and
                all(self.scan(x, w)[0] == 'closes' for x in self.rows for w in self.R) and
                all(self.scan(1, w)[0] == 'closes' for w in self.Y))

    def hand(self):
        # Yield after every step, including unchanged scans.
        x = 1
        while x <= self.last and not self.closed():
            for w in (self.Y if x == 1 else []) + self.R:
                while x in self.rows and not self.closed():
                    kind, i, _, u, _ = self.step(x, w)
                    yield
                    if kind != 'incomplete':
                        break
                    self.define(u, w[i])
                    yield
            for a in self.letters:
                if x in self.rows and (x, a) not in self.d:
                    self.define(x, a)
                    yield
            x += 1

    def random_step(self, rng):
        # Give scans more weight so large tables get a chance to collapse.
        empty = [(x, a) for x in sorted(self.rows) for a in self.letters if (x, a) not in self.d]
        if empty and rng.randrange(20) == 0:
            self.define(*rng.choice(empty))
        elif self.Y and rng.randrange(4) == 0:
            self.step(1, rng.choice(self.Y))
        else:
            self.step(rng.choice(sorted(self.rows)), rng.choice(self.R))

    def paths(self):
        assert 1 in self.rows
        for (x, a), y in self.d.items():
            assert x in self.rows and y in self.rows and a in self.letters
            assert self.d[y, a.swapcase()] == x
        words, queue = {1: ''}, [1]
        for x in queue:
            for a in self.letters:
                y = self.d.get((x, a))
                if y is not None and y not in words:
                    words[y] = words[x] + a
                    queue.append(y)
        assert words.keys() == self.rows
        return words


def values(G, X, words):
    gens = dict(zip(X, G.GeneratorsOfGroup()))
    out = []
    for w in words:
        g = G.One()
        for a in w:
            g = g * gens[a.lower()]**(1 if a.islower() else -1)
        out.append(g)
    return out


class Reference:
    def __init__(self, t):
        F = gap.FreeGroup(len(t.X))
        G = F / gap(values(F, t.X, t.R))
        H = G.Subgroup(values(G, t.X, t.Y))
        self.index = int(G.Index(H))
        cosets = gap.RightCosets(G, H)
        assert len(cosets) == self.index
        self.base = int(gap.Position(cosets, gap.RightCoset(H, G.One())))
        # Cache the full GAP right-coset equality table, independently of
        # any run. Positions are 1-based. Also obtain GAP's permutations.
        self.mul, self.perm = {}, {}
        for a, g in zip(t.letters, values(G, t.X, t.letters)):
            for i, K in enumerate(cosets, 1):
                L = gap.RightCoset(H, K.Representative() * g)
                j = int(gap.Position(cosets, L))
                assert L == cosets[j-1]
                self.mul[i, a] = j
            if a in t.X:
                p = gap.Permutation(g, cosets, gap.OnRight)
                self.perm[a] = {i: int(gap(i)**p) for i in range(1, self.index+1)}

    def check(self, t):
        c = {}
        for x, w in t.paths().items():
            k = self.base
            for a in w:
                k = self.mul[k, a]
            c[x] = k
        assert all(self.mul[c[x], a] == c[y] for (x, a), y in t.d.items())
        if t.closed():
            assert len(t.rows) == self.index
            assert set(c.values()) == set(range(1, self.index+1))
            for a in t.X:
                assert {c[x]: c[t.d[x, a]] for x in t.rows} == self.perm[a]
            return True
        return False


def finite():
    rng = Random(153)
    cases = [('ab', ['aa', 'bbb', 'ab'*n], [y] if y else [])
             for n, ys in [(2, ['a', 'b', '']), (3, ['b', '']), (4, ['ab']), (5, ['ab', ''])]
             for y in ys]
    cases += [('ab', ['aaaa', 'aaBB', 'baBa'], []), ('a', ['aa', 'aaa'], []),
              ('ab', ['abABB', 'baBAA'], []), ('a', ['aaaaaa'], ['aa']),
              ('a', ['aaaaaa'], ['aaa']),
              ('abc', ['aa', 'bb', 'cc', 'ab'*3, 'bc'*3, 'acac'], ['a', 'b'])]
    for case in cases:
        t = Table(*case)
        ref = Reference(t)
        peak, steps = 1, 0
        ref.check(t)
        for steps, _ in enumerate(t.hand(), 1):
            peak = max(peak, len(t.rows))
            if ref.check(t):
                break
            assert steps < 100000
        assert t.closed()
        count = 0
        for _ in range(20):
            t = Table(*case)
            ref.check(t)
            for _ in range(5000):
                t.random_step(rng)
                if ref.check(t):
                    count += 1
                    break
        print(case, 'index', ref.index, 'steps', steps, 'peak', peak, 'random closed', count, '/ 20', flush=True)


def examples():
    def play(x, w, expected, pair=None):
        old = t.d.copy()
        assert not t.closed()
        if expected is None:
            t.define(x, w)
        else:
            assert t.step(x, w) == expected
        if pair:
            u, a, v = pair
            old[u, a], old[v, a.swapcase()] = v, u
        if not expected or expected[0] != 'coincidence':
            assert t.d == old
        t.paths()

    t = Table('ab', ['aa', 'bbb', 'abab'], ['a'])
    play(1, 'a', ('deduction', 0, 1, 1, 1), (1, 'a', 1))
    play(1, 'bbb', ('incomplete', 0, 3, 1, 1))
    play(1, 'b', None, (1, 'b', 2))
    play(1, 'bbb', ('incomplete', 1, 3, 2, 1))
    play(2, 'b', None, (2, 'b', 3))
    play(1, 'bbb', ('deduction', 2, 3, 3, 1), (3, 'b', 1))
    play(1, 'abab', ('deduction', 2, 3, 2, 3), (2, 'a', 3))
    play(2, 'aa', ('deduction', 1, 2, 3, 2), (3, 'a', 2))
    assert t.closed() and [[t.d[x, a] for a in 'aAbB'] for x in sorted(t.rows)] == [
        [1, 1, 2, 3], [3, 3, 3, 1], [2, 2, 1, 2]]
    t = Table('a', ['aa', 'aaa'], [])
    play(1, 'aa', ('incomplete', 0, 2, 1, 1))
    play(1, 'a', None, (1, 'a', 2))
    play(1, 'aa', ('deduction', 1, 2, 2, 1), (2, 'a', 1))
    assert t.complete() and t.rows == {1, 2}
    play(1, 'aaa', ('coincidence', 3, 3, 2, 1))
    assert t.closed() and t.rows == {1} and t.d == {(1, 'a'): 1, (1, 'A'): 1}
    t = Table('ab', ['aa', 'bb'], [])
    steps = t.hand()
    for m in range(1, 61):
        for _ in range(6 if m == 1 else 4):
            next(steps)
            assert not t.closed()
        assert t.paths() == {i: (('ab' if i % 2 == 0 else 'ba')*m)[:i//2]
                             for i in range(1, m+3)}
        assert all(any((i, a) not in t.d for a in t.letters) for i in (m+1, m+2))
    print('Examples 1, 2 and 3 (60 rows treated) passed')


def witnesses():
    t = Table('a', [], ['aa'])
    ref = Reference(t)
    t.add(1, 'a', 1)
    assert t.paths() == {1: ''} and t.complete() and t.closed()
    assert t.scan(1, 'aa') == ('closes', 2, 2, 1, 1)
    assert ref.index == 2 and ref.mul[ref.base, 'a'] != ref.base
    t = Table('a', ['aa'], [])
    for n in range(1, 201):
        t.define(n, 'a')
        assert t.rows == set(range(1, n+2)) and not t.closed()
        assert t.d == ({(m, 'a'): m+1 for m in range(1, n+1)} |
                       {(m+1, 'A'): m for m in range(1, n+1)})
        if n == 2:
            assert t.scan(1, 'aa') == ('coincidence', 2, 2, 3, 1)
    for t in (Table('a', [], ['aa']), Table('a', ['aa'], [])):
        for _ in t.hand():
            pass
        assert t.closed() and t.rows == {1, 2}
    print('Both witnesses passed (200 definitions, both hand runs closed at index 2)')


examples()
witnesses()
finite()
