import assert from "node:assert/strict";
import test from "node:test";
import { FF, QQ, columns, dot, kernel, mod, q, rank, reduce, solve, times, type Q } from "../../components/study/hands/lin-shared/exact.ts";
import { inWholes, nameOf, relations, superfluous, type P2 } from "../../components/study/hands/lin-bases/names.ts";
import { choose, powersOf, rows, total, value } from "../../components/study/hands/lin-bases/differences.ts";
import { choices, type V3 } from "../../components/study/hands/lin-bases/keep.ts";
import { MAPS, diagonal, square, tableIn } from "../../components/study/hands/lin-bases/tables.ts";
import { CORNERS, groups, inner, plane, type V3 as W3 } from "../../components/study/hands/lin-spaces/cube.ts";
import { hours } from "../../components/study/hands/lin-spaces/hours.ts";
import { PRIMES, byPowers, good, parts, period, powers, sum } from "../../components/study/hands/lin-spaces/lists.ts";
import { reach, state, type Net } from "../../components/study/hands/lin-spaces/network.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
/** All lists of n entries from the given ones. */
const all = <T,>(n: number, from: T[]): T[][] => (n ? all(n - 1, from).flatMap((l) => from.map((x) => [...l, x])) : [[]]);
const num = ([n, d]: Q) => n / d;

test("elimination: solutions, witnesses and kernels, against a list of all vectors over two and three elements", () => {
  for (const p of [2, 3]) {
    const F = FF(p);
    for (const [m, n] of [[2, 2], [2, 3], [3, 2]])
      for (const flat of all(m * n, upTo(p)).filter((_, i) => p === 2 || i % 7 === 0)) {
        const A = upTo(m).map((i) => flat.slice(i * n, i * n + n));
        const send = (x: number[]) => A.map((r) => dot(F, r, x));
        const zeros = all(n, upTo(p)).filter((x) => send(x).every((v) => !v));
        assert.equal(p ** kernel(F, A).length, zeros.length);
        assert.equal(rank(F, A) + kernel(F, A).length, n);
        assert.deepEqual(times(F, reduce(F, A).E, A), reduce(F, A).R);
        for (const b of all(m, upTo(p))) {
          const { x, witness } = solve(F, A, b);
          assert.equal(!!x, all(n, upTo(p)).some((v) => send(v).join() === b.join()));
          if (x) assert.deepEqual(send(x), b);
          else {
            assert.ok(times(F, [witness!], A)[0].every((v) => !v));
            assert.equal(dot(F, witness!, b), 1);
          }
        }
      }
  }
});

test("good lists: the parts, the sum of ten, and the two lists of powers", () => {
  for (const [x, y, a, b, c, d] of all(6, [-2, 0, 1, 3])) {
    const own = good(x, y);
    assert.equal(sum(own), 11 * own[6]);
    const p = parts([a, b], [c, d], [x, y]);
    if (a * d - b * c) assert.ok(p);
    if (p) good(a, b).forEach((v, i) => assert.ok(Math.abs(num(p[0]) * v + num(p[1]) * good(c, d)[i] - own[i]) < 1e-9));
  }
  for (const { p, roots } of PRIMES) {
    assert.deepEqual(upTo(p).filter((l) => mod(l * l - l - 1, p) === 0), roots);
    const home = roots.map((l) => period(l, p));
    for (const x of upTo(p)) for (const y of upTo(p)) {
      const c = byPowers(p, roots, x, y);
      const [u, v] = roots.map((l, i) => powers(l, c[i], p, 28));
      assert.deepEqual(good(x, y, 28).map((n) => mod(n, p)), u.map((n, i) => mod(n + v[i], p)));
      for (let k = 1; k <= 28; k++) if (home.every((h) => k % h === 0)) assert.equal(mod(sum(good(x, y, k)), p), 0);
    }
    // For any other number of terms some list has another sum.
    for (let k = 1; k <= 28; k++) if (home.some((h) => k % h)) assert.ok([[1, 0], [0, 1]].some(([x, y]) => mod(sum(good(x, y, k)), p)));
  }
});

test("lamps: every network of four, every wish, with switches against a list of all ways", () => {
  const pairs: [number, number][] = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
  for (const some of all(6, [0, 1])) {
    const net: Net = { n: 4, edges: pairs.filter((_, i) => some[i]) };
    const can = new Set(all(net.edges.length, [0, 1]).map((x) => state(net, x.map((v) => q(v)), false).map(num).join()));
    for (const goal of all(4, [0, 1]))
      for (const dials of [false, true]) {
        const { x, witness } = reach(net, goal, dials);
        if (!dials) assert.equal(!!x, can.has(goal.join()));
        if (x) assert.deepEqual(state(net, x, dials).map(num), goal);
        else {
          const y = witness!.map(num);
          assert.ok(y.every((v) => [-1, 0, 1].includes(v)));
          const at = goal.reduce((s, g, i) => s + g * y[i], 0);
          for (const [a, b] of net.edges) assert.equal(dials ? y[a] + y[b] : (y[a] + y[b]) % 2, 0);
          assert.ok(dials ? at !== 0 : at % 2 !== 0);
        }
      }
  }
});

test("the clock: the solutions are the hours that go to 0, turned by one of them, or there are none", () => {
  for (let n = 2; n <= 24; n++) for (const a of upTo(n)) for (const b of upTo(n)) {
    const [zero, some] = [hours(n, a, 0), hours(n, a, b)];
    if (some.length) assert.deepEqual(some, zero.map((k) => mod(some[0] + k, n)).sort((x, y) => x - y));
    if (zero.length === 1) assert.equal(some.length, 1);
  }
});

test("the cube: corners look the same exactly if they have the same place in the picture, and measurements that vanish on w agree there", () => {
  const range = [-3, -1, 0, 1, 2];
  for (const w of all(3, range) as W3[]) {
    if (!w.some(Boolean)) {
      assert.equal(groups(w).length, 8);
      continue;
    }
    const [e, f] = plane(w);
    const at = (i: number) => [inner(CORNERS[i], e), inner(CORNERS[i], f)];
    const g = groups(w);
    for (const i of upTo(8)) for (const j of upTo(8)) {
      const [[a, b], [c, d]] = [at(i), at(j)];
      assert.equal(g.some((s) => s.includes(i) && s.includes(j)), Math.hypot(a - c, b - d) < 1e-9);
    }
    assert.ok(g.every((s) => s.length <= 2));
    for (const m of all(3, [-1, 0, 2])) if (!inner(m, w)) for (const s of g) assert.equal(new Set(s.map((i) => inner(m, CORNERS[i]))).size, 1);
  }
  assert.deepEqual([[1, 1, 1], [1, 1, 0], [0, 1, 0], [2, 1, 1]].map((w) => groups(w as W3).length), [7, 6, 4, 8]);
});

test("names in a family of the plane", () => {
  const some = (all(2, [-1, 0, 2]) as P2[]);
  for (const size of [0, 1, 2, 3])
    for (const b of all(size, some) as P2[][]) {
      const zero = relations(b);
      const r = b.length ? rank(QQ, columns(b.map((v) => v.map((n) => q(n))), 2)) : 0;
      assert.equal(zero.length, size - r);
      for (const z of zero) {
        const n = inWholes(z);
        assert.ok(n.every(Number.isInteger) && n.find(Boolean)! > 0);
        for (const k of [0, 1]) assert.equal(n.reduce((s, c, i) => s + c * b[i][k], 0), 0);
      }
      // A member can be spared exactly if it occurs in a relation.
      assert.deepEqual(superfluous(b), upTo(size).filter((i) => zero.some((z) => z[i][0])));
      for (const v of [[3, 1], [0, 0], [2, 2]] as P2[]) {
        const name = nameOf(b, v);
        if (name) for (const k of [0, 1]) assert.ok(Math.abs(name.reduce((s, c, i) => s + num(c) * b[i][k], 0) - v[k]) < 1e-9);
        else assert.ok(r < 2);
      }
    }
});

test("differences: the polynomial has the four values, and the long sum is right", () => {
  assert.equal(choose(100, 3), 161700);
  for (const v of all(4, [-3, 0, 1, 8])) {
    const c = rows(v).map((r) => r[0]);
    const a = powersOf(c);
    const p = (x: number) => a.reduce((s, k, i) => s + num(k) * x ** i, 0);
    for (let x = 0; x < 7; x++) assert.ok(Math.abs(p(x) - value(c, x)) < 1e-6 && (x > 3 || value(c, x) === v[x]));
    assert.equal(total(c, 100), upTo(100).reduce((s, x) => s + value(c, x), 0));
  }
});

test("one map in every basis: the square is what the map does twice", () => {
  const expected = [(T: Q[][]) => [[q(1), q(0)], [q(0), q(1)]], (T: Q[][]) => T, () => [[q(0), q(0)], [q(0), q(0)]], () => [[q(-1), q(0)], [q(0), q(-1)]]];
  MAPS.forEach(({ A }, k) => {
    let simple = false;
    for (const b of all(2, all(2, [-2, -1, 0, 1, 2]) as P2[]) as [P2, P2][]) {
      const T = tableIn(A, b);
      assert.equal(!T, b[0][0] * b[1][1] === b[0][1] * b[1][0]);
      if (!T) continue;
      assert.deepEqual(square(T), expected[k](T));
      simple ||= diagonal(T);
      // The columns are the images of the basis vectors, written in the basis.
      const P = columns(b.map((v) => v.map((n) => q(n))), 2);
      assert.deepEqual(times(QQ, P, T), times(QQ, A, P));
    }
    assert.equal(simple, k < 2);
  });
});

test("keep what is new: the kept vectors are independent and reach all others", () => {
  const some: V3[] = [[1, 0, 1], [2, 0, 2], [0, 0, 0], [0, 1, 1], [1, 1, 2], [0, 0, 1]];
  for (const list of all(4, some) as V3[][]) {
    const how = choices(list);
    const M = (l: V3[]) => columns(l.map((v) => v.map((n) => q(n))), 3);
    const kept = list.filter((_, i) => !how[i]);
    assert.equal(kept.length, rank(QQ, M(list)));
    how.forEach((h, k) => {
      if (!h) return;
      assert.ok(h.every(({ i }) => i < k && !how[i]));
      for (const j of [0, 1, 2]) assert.equal(h.reduce((s, { i, c }) => s + num(c) * list[i][j], 0), list[k][j]);
    });
  }
});
