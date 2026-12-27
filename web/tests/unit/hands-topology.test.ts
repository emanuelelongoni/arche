import assert from "node:assert/strict";
import test from "node:test";
import { factors } from "../../components/study/hands/top-nearness/euclid.ts";
import { ALL, fault, generated, isTopology, unions } from "../../components/study/hands/top-nearness/family.ts";
import { classes, closed, discrete, namings, opens, toggle, type Order } from "../../components/study/hands/top-nearness/order.ts";
import { POINTS, boundary, closure, interior, name, orbit, swap, type Fill, type Pieces } from "../../components/study/hands/top-nearness/pieces.ts";
import { DIGITS, STROKES, arms, cornerGate, shape, strokeGate, used } from "../../components/study/hands/top-nearness/segments.ts";
import { SIGHTS, broken, core } from "../../components/study/hands/top-nearness/strip.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const subsets = <T>(all: T[]): T[][] => upTo(2 ** all.length).map((m) => all.filter((_, i) => m & (1 << i)));

test("pixels: the fourth rule breaks exactly where no set M does what it asks", () => {
  for (const { from } of SIGHTS)
    for (const set of subsets(upTo(9))) {
      const around = (s: number[], n: number) => from(n).every((m) => s.includes(m));
      const inner = upTo(9).filter((n) => around(set, n));
      assert.deepEqual(core(set, from), inner);
      // The smallest M around n is what n sees.
      assert.deepEqual(broken(set, from), inner.filter((n) => !from(n).every((m) => around(set, m))));
    }
  for (const set of subsets(upTo(8))) assert.deepEqual(broken(set, SIGHTS[2].from), []);
});

test("sets of numbers: closure by sample points, the rules of the closure, and at most fourteen", () => {
  const fills: Fill[] = ["none", "all", "frac", "rest"];
  const many: Pieces[] = [];
  let seed = 7;
  const next = (n: number) => (seed = (seed * 16807) % 2147483647) % n;
  for (let i = 0; i < 3000; i++) many.push({ gaps: upTo(POINTS + 1).map(() => fills[next(4)]), points: upTo(POINTS).map(() => next(2) === 0) });
  let most = 0;
  for (const a of many) {
    const k = closure(a);
    assert.equal(name(closure(k)), name(k));
    assert.equal(name(interior(a)), name(swap(closure(swap(a)))));
    k.points.forEach((p, i) => assert.equal(p, a.points[i] || a.gaps[i] !== "none" || a.gaps[i + 1] !== "none"));
    // A point is on the boundary exactly if it touches the set and the complement.
    const [b, other] = [boundary(a), closure(swap(a))];
    b.points.forEach((p, i) => assert.equal(p, k.points[i] && other.points[i]));
    b.gaps.forEach((g, i) => assert.equal(g === "all", k.gaps[i] === "all" && other.gaps[i] === "all"));
    most = Math.max(most, orbit(a).length);
  }
  assert.equal(most, 14);
  const of = (gaps: Fill[], at: number[]) => orbit({ gaps, points: upTo(POINTS).map((i) => at.includes(i)) }).length;
  assert.equal(of(["none", "all", "none", "none", "none", "none", "none"], []), 4);
  assert.equal(of(["none", "all", "all", "none", "none", "frac", "none"], [3]), 14);
});

test("finite spaces: arrows and open sets are two languages for one thing, 29 and 355", () => {
  for (const [n, count] of [[3, 29], [4, 355]]) {
    const pairs = upTo(n).flatMap((x) => upTo(n).filter((y) => y !== x).map((y) => [x, y]));
    const all = new Map<string, Order>();
    for (const chosen of subsets(pairs)) {
      const le = discrete(n);
      for (const [x, y] of chosen) le[x][y] = true;
      const c = closed(le);
      all.set(JSON.stringify(c), c);
    }
    assert.equal(all.size, count);
    assert.equal(new Set([...all.values()].map((le) => JSON.stringify(opens(le)))).size, count);
    for (const le of all.values()) {
      const u = opens(le);
      for (const x of upTo(n)) for (const y of upTo(n)) assert.equal(le[x][y], u.every((s) => !s.includes(x) || s.includes(y)));
      for (const [x, y] of pairs) {
        const t = toggle(le, x, y);
        assert.deepEqual(closed(t.le), t.le);
        assert.equal(t.le[x][y], !le[x][y] || t.by !== undefined);
      }
      assert.equal(classes(le).flat().length, n);
    }
    // Each shape is counted as often as it has names.
    const shapes = [...all.values()].reduce((s, le) => s + 1 / namings(le), 0);
    assert.ok(Math.abs(shapes - (n === 3 ? 9 : 33)) < 1e-9);
  }
});

test("families on three points: the two conditions decide, and what is generated is the smallest topology", () => {
  const every = subsets(upTo(8));
  const topologies = every.filter(isTopology);
  assert.equal(topologies.length, 29);
  for (const f of every) {
    assert.equal(fault(f) === null, isTopology(unions(f)));
    const g = generated(f);
    assert.ok(isTopology(g) && g.includes(ALL));
    for (const t of topologies) if (f.every((s) => t.includes(s))) assert.ok(g.every((s) => t.includes(s)));
  }
});

test("the product of some primes, plus one, has only other prime divisors", () => {
  assert.deepEqual(factors(30031), [59, 509]);
  for (const list of subsets([2, 3, 5, 7, 11, 13, 17])) {
    const n = list.reduce((a, b) => a * b, 1) + 1;
    const f = factors(n);
    assert.equal(f.reduce((a, b) => a * b, 1), n);
    assert.ok(f.every((p) => !list.includes(p) && factors(p).length === 1));
  }
});

test("figures of strokes: gates by walking on a fine grid, and the digits that are one space", () => {
  const gates = (on: boolean[]) => ({ corners: used(on).filter((c) => !cornerGate(on, c)), strokes: upTo(7).filter((i) => on[i] && !strokeGate(on, i)) });
  // Each stroke as a path of four steps; a point is a gate if its removal leaves two others without a way.
  const slow = (on: boolean[], lost: string) => {
    const links = STROKES.flatMap(([a, b], i) => (on[i] ? [[`${a}`, `${i}x`], [`${i}x`, `${i}y`], [`${i}y`, `${i}z`], [`${i}z`, `${b}`]] : [])).filter((l) => !l.includes(lost));
    const all = [...new Set(STROKES.flatMap(([a, b], i) => (on[i] ? [`${a}`, `${b}`, `${i}x`, `${i}y`, `${i}z`] : [])))].filter((p) => p !== lost);
    const seen = new Set([all[0]]);
    for (const p of seen) for (const l of links) if (l.includes(p)) l.forEach((q) => seen.add(q));
    return seen.size < all.length;
  };
  for (const on of subsets(upTo(7)).slice(1).map((s) => upTo(7).map((i) => s.includes(i)))) {
    for (const c of used(on)) assert.equal(cornerGate(on, c), slow(on, `${c}`));
    for (const i of upTo(7)) if (on[i]) assert.equal(strokeGate(on, i), slow(on, `${i}y`));
  }
  const kinds = Map.groupBy(upTo(10), (d) => shape(DIGITS[d]));
  assert.deepEqual([...kinds.values()], [[0], [1, 2, 5, 7], [3, 4], [6, 9], [8]]);
  assert.deepEqual(gates(DIGITS[1]), { corners: [1, 5], strokes: [] });
  assert.equal(gates(DIGITS[8]).corners.length, 6);
  assert.equal(arms(DIGITS[8], 2), 3);
});
