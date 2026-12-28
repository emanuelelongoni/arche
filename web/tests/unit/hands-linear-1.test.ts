import assert from "node:assert/strict";
import test from "node:test";
import { FF, QQ, columns, dot, kernel, mod, q, rank, reduce, solve, times, type Q } from "../../components/study/hands/lin-shared/exact.ts";
import { inWholes, nameOf, relations, superfluous, type P2 } from "../../components/study/hands/lin-bases/names.ts";
import { choose, powersOf, rows, total, value } from "../../components/study/hands/lin-bases/differences.ts";
import { choices, type V3 } from "../../components/study/hands/lin-bases/keep.ts";
import { balance } from "../../components/study/hands/lin-dimension/balance.ts";
import { FIRST, free } from "../../components/study/hands/lin-dimension/chairs-rule.ts";
import { sizes } from "../../components/study/hands/lin-dimension/flats.ts";
import { forced, nothing, through } from "../../components/study/hands/lin-dimension/points.ts";
import { copied } from "../../components/study/hands/lin-dual/copies.ts";
import { dim, equations, stranger } from "../../components/study/hands/lin-dual/equations.ts";
import { SQUARE, after, buttons, plan } from "../../components/study/hands/lin-dual/hall-plan.ts";
import { area, curve, hidden, places, weights } from "../../components/study/hands/lin-dual/weights.ts";
import { MAPS, diagonal, square, tableIn } from "../../components/study/hands/lin-bases/tables.ts";
import { CORNERS, groups, inner, plane, type V3 as W3 } from "../../components/study/hands/lin-spaces/cube.ts";
import { add, many, rankOf, swap, turned } from "../../components/study/hands/lin-rank/coins.ts";
import { chains, drops, grows, matrix, pulled } from "../../components/study/hands/lin-rank/chains.ts";
import { different, pair, solutions, sums } from "../../components/study/hands/lin-invariant/sums.ts";
import { det, good as nonzero, part, size } from "../../components/study/hands/lin-rank/minors.ts";
import { fill } from "../../components/study/hands/lin-systems/margins.ts";
import { ORDERS, lu, minors } from "../../components/study/hands/lin-pivot/lu.ts";
import { end, exact, exchange, plus, same, times as scaled } from "../../components/study/hands/lin-pivot/road.ts";
import { ofOperator, ofVector, apply, exact as rational, one, powers as powersIn, remainder, roots, walk } from "../../components/study/hands/lin-shared/poly.ts";
import { act, after as later, det as det2, direction, keptLines, mirrored, nearby, product as twice, scalar, trace as trace2, type V2 } from "../../components/study/hands/lin-invariant/plane.ts";
import { count, once } from "../../components/study/hands/lin-invariant/room.ts";
import { combined, order } from "../../components/study/hands/lin-annihilate/columns.ts";
import { list, made, minus, nothing as zeros, product, reduced, trace, upTo as firstPowers } from "../../components/study/hands/lin-annihilate/rules.ts";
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

test("polynomials through chosen points: the values, one more for each place that is missing, and the sixth value", () => {
  for (const v of [[3, 1, 4, 1, 5], [0, 1, 2, 3, 4], [3, 1, 4, 1], [2, 0, 0, 2, 6], [-6, 12, -6], [7]]) {
    const c = through(v);
    v.forEach((y, x) => assert.equal(num(c.reduceRight<Q>((s, a) => QQ.add(QQ.mul(s, q(x)), a), q(0))), y));
    v.forEach((_, x) => assert.equal(Math.abs(nothing(v.length, x)), 0));
    assert.notEqual(nothing(v.length, v.length), 0);
  }
  assert.deepEqual(through([3, 1, 4, 1, 5]), [q(3), q(-85, 6), q(19), q(-47, 6), q(1)]);
  assert.equal(forced([2, 0, 0, 2, 6]), 12);
  assert.equal(forced([3, 1, 4, 1, 5]), 53);
});

test("kernel and image: two parts of one basis", () => {
  const send = (rows: number[][], v: number[]) => rows.map((r) => r.reduce((s, a, i) => s + a * v[i], 0));
  for (const flat of all(6, [-1, 0, 2])) {
    const rows = [flat.slice(0, 3), flat.slice(3)];
    const { lost, kept } = balance(rows);
    assert.equal(lost.length + kept.length, 3);
    assert.equal(rank(QQ, [...lost, ...kept.map((k) => k.v)].map((v) => v.map((n) => q(n)))), 3);
    for (const v of lost) assert.deepEqual(send(rows, v).map(Math.abs), [0, 0]);
    for (const { v, to } of kept) assert.deepEqual(send(rows, v), to);
    if (kept.length) assert.equal(rank(QQ, kept.map((k) => k.to.map((n) => q(n)))), kept.length);
    assert.equal(kept.length, rank(QQ, rows.map((r) => r.map((n) => q(n)))));
  }
});

test("three lines or three planes: when the rule for counting is right", () => {
  const vs = all(3, [-1, 0, 1]).filter((v) => v.some(Boolean)) as W3[];
  const line = (v: W3) => (v[0] || v[1] || v[2]) < 0 ? v.map((x) => -x || 0).join() : v.join();
  for (const u of vs.slice(0, 13))
    for (const v of vs)
      for (const w of vs) {
        const r = rank(QQ, [u, v, w].map((x) => x.map((n) => q(n))));
        const bad = r === 2 && new Set([u, v, w].map(line)).size === 3;
        const [lines, planes] = [sizes([u, v, w], false), sizes([u, v, w], true)];
        assert.equal(lines.sum, r);
        assert.equal(lines.rule !== lines.sum, bad);
        assert.equal(planes.rule !== planes.sum, bad);
        assert.equal(planes.sum, r === 1 ? 2 : 3);
        assert.equal(planes.three, 3 - r);
        if (bad) assert.deepEqual([lines.rule, planes.rule], [3, 4]);
      }
  // A vector 0 gives the space {0}, or the whole space.
  assert.deepEqual(sizes([[0, 0, 0], [1, 0, 0], [0, 1, 0]], false).one, [0, 1, 1]);
  assert.deepEqual(sizes([[0, 0, 0], [1, 0, 0], [0, 1, 0]], true).one, [3, 2, 2]);
});

test("chairs: whoever can be replaced leaves a basis behind, and nobody else", () => {
  const basis = (l: number[][]) => rank(QQ, l.map((v) => v.map((n) => q(n)))) === 3;
  const news = all(3, [-1, 0, 2]) as W3[];
  for (const u of news)
    for (const seats of [FIRST, ...free(FIRST, u).map((i) => FIRST.map((s, j) => (j === i ? { kind: "u" as const, no: 1, v: u } : s)))])
      for (const v of news) {
        const can = seats.flatMap((s, i) => (s.kind === "w" && basis(seats.map((o, j) => (j === i ? v : o.v))) ? [i] : []));
        assert.deepEqual(free(seats, v), can);
      }
});

test("equations of vectors, and a stranger who is found out", () => {
  const vs = all(3, [-1, 0, 1]) as W3[];
  const by = (a: number[], b: Q[]) => dot(QQ, a.map((n) => q(n)), b);
  for (const u of vs)
    for (const v of vs) {
      const e = equations([u, v]);
      assert.equal(e.length, 3 - dim([u, v]));
      for (const x of e) for (const y of [u, v]) assert.equal(0 + x[0] * y[0] + x[1] * y[1] + x[2] * y[2], 0);
      for (const w of [[1, 0, 0], [1, -1, 1], [0, 0, 0], [2, 3, 1]] as W3[]) {
        const s: ReturnType<typeof stranger> = stranger([u, v], w);
        if (s.by) assert.deepEqual([0, 1, 2].map((i) => QQ.add(QQ.mul(s.by[0], q(u[i])), QQ.mul(s.by[1], q(v[i])))), w.map((n) => q(n)));
        else assert.deepEqual([u, v, w].map((x) => by(x, s.witness)), [q(0), q(0), q(1)]);
      }
    }
  assert.deepEqual(equations([[1, 1, 0], [0, 1, 1]]), [[1, -1, 1]]);
  assert.deepEqual(stranger([], [0, 0, 0]), { by: [] });
  assert.deepEqual(stranger([], [0, 2, 0]).witness, [q(0), q(1, 2), q(0)]);
});

test("weights for the area: right for every parabola, or two parabolas with the same heights and different areas", () => {
  const f = (c: Q[], t: number) => c.reduceRight<Q>((s, a) => QQ.add(QQ.mul(s, q(t, 12)), a), q(0));
  for (const t of all(3, upTo(13))) {
    const at = places(t);
    const w = weights(at);
    if (w) for (const c of [[1, 0, 0], [0, 1, 0], [0, 0, 1], [2, -3, 5]].map((l) => l.map((n) => q(n)))) assert.deepEqual(dot(QQ, w, at.map((p) => f(c, p))), area(c));
    assert.equal(!!w, at.length === 3 || (at.length === 2 && hidden(at)[0] === 0));
  }
  assert.deepEqual(weights([0, 6, 12]), [q(1, 6), q(2, 3), q(1, 6)]);
  assert.deepEqual(weights([0, 3, 12]), [q(-1, 6), q(8, 9), q(5, 18)]);
  assert.deepEqual(weights([0, 8]), [q(1, 4), q(3, 4)]);
  assert.deepEqual(curve([0, 6, 12], [0, 1, 4]), [q(0), q(0), q(4)]);
});

test("the hall: a shortest plan, or lamps that speak against it; all on is always possible", () => {
  for (const n of [1, 2, 3, 4]) {
    const pairs = upTo(n).flatMap((a) => upTo(a).map((b) => [b, a] as [number, number]));
    for (const on of all(pairs.length, [false, true])) {
      const net = { n, edges: pairs.filter((_, i) => on[i]) };
      const reached = new Map<string, number>();
      for (const x of all(n, [0, 1])) {
        const s = after(net, x).join();
        const k = x.filter(Boolean).length;
        reached.set(s, Math.min(k, reached.get(s) ?? n));
      }
      assert.ok(reached.has(Array(n).fill(1).join()));
      for (const goal of all(n, [0, 1])) {
        const { x, witness } = plan(net, goal);
        assert.equal(!!x, reached.has(goal.join()));
        if (x) assert.equal(x.filter(Boolean).length, reached.get(after(net, x).join()));
        if (x) assert.deepEqual(after(net, x), goal);
        if (witness) {
          for (const r of upTo(n)) assert.equal(buttons(net).reduce<number>((s, row, i) => s + row[r] * witness[i], 0) % 2, 0);
          assert.equal(goal.reduce((s, g, i) => s + g * witness[i], 0) % 2, 1);
          assert.equal(witness.filter(Boolean).length % 2, 0);
        }
      }
    }
  }
  assert.deepEqual(plan(SQUARE, Array(9).fill(1)).x, [1, 0, 1, 0, 1, 0, 1, 0, 1]);
  assert.deepEqual(copied(2, 1000), { amount: 2000, perKilo: 2000000, back: 2 });
});

const threeByThree = (from: number[], every = 1) =>
  all(9, from)
    .filter((_, i) => i % every === 0)
    .map((l) => [l.slice(0, 3), l.slice(3, 6), l.slice(6)]);

test("the largest square part with a determinant other than 0 has the size of the rank", () => {
  assert.equal(det([]), 1);
  assert.equal(det([[2, 1, 1], [4, 3, 3], [8, 7, 9]]), 4);
  for (const a of threeByThree([-1, 0, 2], 7)) {
    const r = rank(QQ, a.map((s) => s.map((n) => q(n))));
    assert.equal(size(a), r);
    for (const k of [0, 1, 2, 3]) assert.equal(nonzero(a, k).length > 0, k <= r);
    for (const { rows, cols } of nonzero(a, 2)) assert.notEqual(det(part(a, rows, cols)), 0);
  }
});

test("tables of zeros and ones: how many have each rank, and which are met by steps", () => {
  for (const n of [2, 3]) {
    const tables = all(n * n, [0, 1]).map((l) => upTo(n).map((i) => l.slice(i * n, i * n + n)));
    for (const r of upTo(n + 1)) assert.equal(tables.filter((a) => rankOf(a) === r).length, many(n, r));
    const classes = new Set<string>();
    const met = new Set<string>();
    for (const a of tables) {
      if (met.has(a.join(";"))) continue;
      const here = [a];
      met.add(a.join(";"));
      for (const b of here)
        for (const f of [(x: number[][]) => add(x, 0, 1), (x: number[][]) => add(x, n - 1, 0), (x: number[][]) => swap(x, 0, 1), (x: number[][]) => swap(x, 0, n - 1)])
          for (const c of [f(b), turned(f(turned(b)))])
            if (!met.has(c.join(";"))) {
              met.add(c.join(";"));
              here.push(c);
            }
      assert.ok(here.every((b) => rankOf(b) === rankOf(a)));
      assert.equal(here.length, many(n, rankOf(a)));
      classes.add(a.join(";"));
    }
    assert.equal(classes.size, n + 1);
  }
});

test("a table with given sums: the corner is asked for twice", () => {
  for (const own of all(4, [-3, 0, 5]))
    for (const [r, c] of [[[6, 15, 24], [12, 15, 19]], [[6, 15, 24], [12, 15, 18]], [[-2, 7, 0], [1, 1, 9]]]) {
      const { table, byRow, byColumn } = fill(own, r, c);
      assert.equal(byRow - byColumn, r[0] + r[1] + r[2] - c[0] - c[1] - c[2]);
      table.forEach((s, i) => assert.equal(s[0] + s[1] + s[2], r[i]));
      for (const j of [0, 1]) assert.equal(table[0][j] + table[1][j] + table[2][j], c[j]);
    }
});

test("three equations: the contradiction uses as few of them as the tool says", () => {
  for (const flat of all(9, [-1, 0, 1]).filter((_, i) => i % 5 === 0)) {
    const e = [flat.slice(0, 3), flat.slice(3, 6), flat.slice(6)];
    const A = e.map((r) => r.slice(0, 2).map((n) => q(n)));
    const { witness } = solve(QQ, A, e.map((r) => q(r[2])));
    if (!witness) continue;
    const used = upTo(3).filter((i) => witness[i][0]);
    if (used.length === 3) assert.equal(rank(QQ, A), 2);
    if (used.length === 2) {
      const [a, b] = used.map((i) => e[i]);
      assert.ok(a[0] * b[1] === a[1] * b[0]);
      assert.ok((a[0] || a[1]) && (b[0] || b[1]));
    }
    if (used.length === 1) assert.ok(!e[used[0]][0] && !e[used[0]][1] && e[used[0]][2]);
  }
});

test("two triangular factors: exactly if no corner determinant is 0, and some order of the rows always works", () => {
  for (const a of threeByThree([-1, 0, 2], 5)) {
    const { L, U, stop } = lu(a);
    const m = minors(a);
    if (stop === undefined) {
      assert.deepEqual(times(QQ, L, U).map((r) => r.map(num)), a);
      if (m[2]) m.forEach((d, k) => assert.ok(Math.abs(num(U[k][k]) - d / (k ? m[k - 1] : 1)) < 1e-9));
    }
    if (m[2]) {
      assert.equal(stop === undefined, m.every((d) => d));
      if (stop !== undefined) assert.equal(m.findIndex((d) => !d), stop);
      assert.ok(ORDERS.some((o) => lu(o.map((i) => a[i])).stop === undefined));
    }
  }
});

test("no step moves the end of the road", () => {
  for (const flat of all(6, [-1, 0, 2])) {
    const a = exact([flat.slice(0, 3), flat.slice(3)]);
    const { R, pivots } = end(a);
    for (const b of [plus(a, 0, 1, q(-3, 2)), plus(a, 1, 0, q(5)), scaled(a, 0, q(-1, 7)), scaled(a, 1, q(4)), exchange(a)]) assert.ok(same(end(b).R, R));
    for (const c of all(2, [-2, 0, 3])) {
      const v = upTo(3).map((j) => num(R[0][j]) * c[0] + num(R[1][j]) * c[1]);
      const first = v.findIndex((n) => n);
      if (first >= 0) assert.ok(pivots.includes(first));
      pivots.forEach((p, i) => assert.equal(v[p] - c[i], 0));
    }
  }
});

const twoByTwo = (from: number[]) => all(4, from).map((l) => [l.slice(0, 2), l.slice(2)]);
const near = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-9 * (1 + Math.abs(b)), `${a} and ${b}`);

test("the map with the factors 5 and 2, and the lines that a matrix keeps", () => {
  for (const v of all(2, [-3, -1, 0, 2, 3]) as V2[]) {
    let w = v;
    for (let n = 0; n <= 10; n++, w = act([[4, 1], [2, 3]], w)) assert.deepEqual(later(v, n).map((x) => x || 0), w.map((x) => x || 0));
  }
  for (const m of twoByTwo([-3, -1, 0, 1, 4])) {
    const { exact: r, text, near: l } = roots(trace2(m), det2(m));
    assert.equal(l.length > 0, trace2(m) ** 2 >= 4 * det2(m));
    assert.equal(!!r || !!text, l.length > 0);
    if (r) assert.deepEqual(r.map(num), l);
    if (scalar(m)) continue;
    for (const x of l) {
      const v = direction(m, x);
      assert.ok(Math.hypot(...v) > 1e-6);
      act(m, v).forEach((n, i) => near(n - x * v[i], 0));
      const found = all(2, upTo(9).map((n) => n - 4)).some((u) => (u[0] || u[1]) && act(m, u as V2).every((n, i) => n === x * u[i]));
      assert.equal(nearby(m, x), found);
    }
  }
  assert.equal(roots(7, 8).text, "(7 ± √17)/2");
  assert.equal(roots(2, -1).text, "1 ± √2");
  assert.equal(roots(0, -8).text, "± 2√2");
  assert.equal(roots(2, -11).text, "1 ± 2√3");
});

test("lines that are kept over the remainders by p", () => {
  for (const p of [2, 3, 5, 7])
    for (const m of twoByTwo([-1, 0, 1, 3])) {
      const lines = keptLines(m, p);
      const values = new Set(upTo(p).filter((t) => mod(t * t - trace2(m) * t + det2(m), p) === 0));
      assert.deepEqual(new Set(lines.map((o) => o.l)), values);
      assert.ok([0, 1, 2, p + 1].includes(lines.length));
    }
  assert.deepEqual([2, 3, 5, 7].map((p) => keptLines([[0, 1], [-1, 0]], p).length), [1, 0, 2, 0]);
});

test("AB and BA: the same polynomial, and one operator unless exactly one of them is a multiple of 1", () => {
  const some = twoByTwo([-1, 0, 2]).filter((_, i) => i % 3 === 0);
  for (const a of some)
    for (const b of some) {
      const [x, y] = [twice(a, b), twice(b, a)];
      assert.ok(trace2(x) === trace2(y));
      assert.ok(det2(x) === det2(y));
      // P with xP = Py: four equations for the entries of P; is there an invertible one?
      const rows = [0, 1].flatMap((i) => [0, 1].map((j) => [0, 1].flatMap((k) => [0, 1].map((l) => q((l === j ? x[i][k] : 0) - (k === i ? y[l][j] : 0))))));
      const ps = kernel(QQ, rows).map((v) => v.map(num));
      const mixed = all(ps.length, [-1, 0, 1, 2]).map((c) => upTo(4).map((i) => c.reduce((s, n, k) => s + n * ps[k][i], 0)));
      assert.equal(mixed.some((v) => Math.abs(v[0] * v[3] - v[1] * v[2]) > 1e-9), scalar(x) === scalar(y));
    }
});

test("the mirror takes tables apart, but not modulo 2", () => {
  for (const [b, c] of all(2, upTo(3))) {
    const [[s, n], [k, d]] = mirrored(b, c, 0)!;
    assert.deepEqual([s / n + k / d, s / n - k / d], [b, c]);
    const [[t], [l]] = mirrored(b, c, 3)!;
    assert.deepEqual([mod(t + l, 3), mod(t - l, 3)], [b, c]);
    assert.equal(!!mirrored(b % 2, c % 2, 2), b % 2 === c % 2);
  }
});

test("room for eigenvectors, counted and seen in one product", () => {
  for (const l of all(6, [-1, 0, 2])) {
    const a = [[l[0], l[1], l[2]], [0, l[3], l[4]], [0, 0, l[5]]];
    const c = count(a);
    assert.equal(c.reduce((s, o) => s + o.m, 0), 3);
    assert.ok(c.every((o) => o.d >= 1 && o.d <= o.m));
    const good = c.reduce((s, o) => s + o.d, 0) === 3;
    assert.equal(once(a).flat().every(([n]) => !n), good);
    assert.equal(ofOperator(rational(a)).length - 1 === c.length, good);
  }
});

test("equations of vectors and operators, and remainders", () => {
  const value = (A: Q[][], f: Q[], v: Q[]) => walk([...A, ...A].slice(0, A.length), v).slice(0, f.length).reduce((s, w, i) => s.map((x, j) => QQ.add(x, QQ.mul(f[i], w[j]))), v.map(() => q(0)));
  for (const a of threeByThree([-1, 0, 2], 37)) {
    const A = rational(a);
    const g = ofOperator(A);
    const zero = powersIn(A).slice(0, g.length).reduce((s, m, i) => s.map((r, j) => r.map((x, k) => QQ.add(x, QQ.mul(g[i], m[j][k])))), one(3).map((r) => r.map(() => q(0))));
    assert.ok(zero.flat().every(([n]) => !n));
    let best = 0;
    for (const v of all(3, [0, 1, 3])) {
      const f = ofVector(A, v.map((n) => q(n)));
      best = Math.max(best, f.length);
      assert.ok(value(A, f, v.map((n) => q(n))).every(([n]) => !n));
      assert.ok(f.every(([, d]) => d === 1));
      assert.ok(remainder(g, f).every(([n]) => !n));
    }
    assert.equal(best, g.length);
  }
  for (const a of [[[0, -1], [1, 0]], [[1, 1], [0, 1]], [[1, 0], [0, 2]], [[2, 0], [0, 2]]])
    for (const v of all(2, [-2, 0, 1]))
      for (const p of all(4, [-5, 0, 3])) {
        const r = remainder(p.map((n) => q(n)), ofVector(rational(a), v.map((n) => q(n)))).map(num);
        assert.deepEqual(combined(a, r, v), combined(a, p, v));
      }
  assert.deepEqual(apply(rational([[1, 2], [3, 4]]), [q(1), q(1)]).map(num), [3, 7]);
  for (const n of [2, 6, 12]) for (const x of upTo(n)) assert.equal((order(x, n) * x) % n, 0);
  assert.equal(order(2, 12), 6);
});

test("powers from an equation, zeros that come late, traces and commutators", () => {
  for (const a of twoByTwo([-2, 0, 1, 3])) {
    const [s, d] = [trace2(a), det2(a)];
    firstPowers(a, 6, 0).forEach((m, i) => {
      const [p, r] = reduced(s, -d, i + 1);
      assert.deepEqual(m, a.map((x, k) => x.map((v, l) => p * v + (k === l ? r : 0) || 0)));
    });
  }
  // The latest power at which the zeros come, among all matrices of size two.
  for (const [p, late] of [[2, 2], [4, 4], [8, 6]]) {
    const when = twoByTwo(upTo(p)).map((a) => firstPowers(a, 9, p).findIndex(zeros) + 1);
    assert.equal(Math.max(...when), late);
  }
  for (const p of [2, 3])
    for (const a of threeByThree(upTo(p), p === 2 ? 1 : 5)) {
      const l = firstPowers(a, 6, p);
      assert.equal(l.slice(0, 3).some(zeros), l.some(zeros));
      if (l.some(zeros)) assert.ok(l.every((m) => trace(m, p) === 0));
    }
  for (const a of threeByThree([-1, 0, 2], 11)) {
    const l = firstPowers(a, 3, 0);
    assert.equal(l.some(zeros), l.every((m) => trace(m, 0) === 0));
  }
  const pairs = twoByTwo([0, 1]);
  assert.ok(pairs.some((a) => pairs.some((b) => minus(product(a, b, 2), product(b, a, 2), 2).join() === "1,0,0,1")));
  for (const a of pairs) for (const b of pairs) assert.equal(trace(minus(product(a, b, 0), product(b, a, 0), 0), 0), 0);
});

test("lists with the rule 5 and −6", () => {
  for (const [x, y] of all(2, [-9, -2, 0, 1, 2, 3, 6])) {
    const { e, moved, three, two } = made(x, y);
    const l = list(x, y, 9);
    const [first, next] = [list(0, 1, 10), list(0, 1, 10).slice(1)];
    l.forEach((n, m) => {
      assert.ok(n === e * first[m] + moved * next[m]);
      assert.ok(n === three * 3 ** m + two * 2 ** m);
    });
    assert.equal(l[0] * l[2] !== l[1] * l[1], !!three && !!two);
  }
});

test("the ranks of the powers: the lists that occur are those whose drops never grow", () => {
  const F = FF(2);
  const ranks = (a: number[][], m: number) => {
    const l = [a.length];
    for (let x = a; l.length <= m; x = times(F, x, a)) l.push(rank(F, x));
    return l;
  };
  // Every list that a matrix with three rows over two elements has, against every list without a growing drop.
  const seen = new Set(all(9, [0, 1]).map((v) => ranks([v.slice(0, 3), v.slice(3, 6), v.slice(6)], 4).join()));
  const falling = (n: number) => all(4, upTo(n + 1)).map((l) => [n, ...l]).filter((l) => drops(l).every((d) => d >= 0));
  assert.deepEqual([...seen].sort(), falling(3).filter((l) => grows(l) < 0).map((l) => l.join()).sort());
  for (const n of [1, 2, 3, 4, 5, 6])
    for (const l of falling(n)) {
      assert.deepEqual(pulled(l, 2, l[2]), l);
      for (const k of upTo(5)) assert.ok(drops(pulled(l, k, 1)).every((d) => d >= 0));
      if (grows(l) >= 0) continue;
      const { lengths, kept } = chains(l);
      assert.equal(lengths.reduce((s, x) => s + x, kept), n);
      assert.deepEqual(ranks(matrix(l), 4), l);
    }
});

test("sums of powers of the three solutions, and when two of them are equal", () => {
  for (const [a, b, c] of all(3, upTo(7).map((i) => i - 3))) {
    const A = [[0, 0, c], [1, 0, b], [0, 1, a]].map((r) => r.map((x) => q(x)));
    const s = sums(a, b, c, 8);
    const { x, m, d } = solutions(a, b, c);
    let P = A;
    for (let k = 1; k <= 8; k++, P = times(QQ, P, A)) {
      assert.equal(num(P[0][0]) + num(P[1][1]) + num(P[2][2]), s[k]);
      assert.ok(Math.abs(x ** k + pair(m, d, k) - s[k]) < 1e-6 * (1 + Math.abs(s[k])));
    }
    // Equal solutions are whole. Then the eigenspaces, counted together, are too small.
    const whole = upTo(41).map((i) => i - 20).filter((t) => t ** 3 === a * t * t + b * t + c);
    const n = different(a, b, c);
    if (n === 3) {
      assert.ok(Math.abs(d) > 1e-6 && Math.abs((x - m) ** 2 - d) > 1e-6);
      continue;
    }
    assert.equal(whole.length, n);
    const own = whole.map((t) => kernel(QQ, A.map((r, i) => r.map((v, j) => (i === j ? q(v[0] - t) : v)))).length);
    assert.ok(own.reduce((u, v) => u + v, 0) < 3);
  }
});
