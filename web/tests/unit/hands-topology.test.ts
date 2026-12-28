import assert from "node:assert/strict";
import test from "node:test";
import { factors } from "../../components/study/hands/top-nearness/euclid.ts";
import { ALL, fault, generated, isTopology, unions } from "../../components/study/hands/top-nearness/family.ts";
import { classes, closed, discrete, namings, opens, toggle, type Order } from "../../components/study/hands/top-nearness/order.ts";
import { POINTS, boundary, closure, interior, name, orbit, swap, type Fill, type Pieces } from "../../components/study/hands/top-nearness/pieces.ts";
import { DIGITS, STROKES, arms, cornerGate, shape, strokeGate, used } from "../../components/study/hands/top-nearness/segments.ts";
import { GATES, MAPS, bound } from "../../components/study/hands/top-built/gates.ts";
import { clash, fitted, glued, height } from "../../components/study/hands/top-built/glue.ts";
import { into } from "../../components/study/hands/top-built/price.ts";
import { UNIT, apart, orbit as shifted } from "../../components/study/hands/top-built/shifts.ts";
import { TERMS, next as returns } from "../../components/study/hands/top-filters/back.ts";
import { inside, point, radius, settled } from "../../components/study/hands/top-filters/choice.ts";
import { limit, open as undecided, type Verdict } from "../../components/study/hands/top-filters/decide.ts";
import { FAMILIES, f as swing, outside } from "../../components/study/hands/top-filters/family.ts";
import { reach, term } from "../../components/study/hands/top-filters/order.ts";
import { SEQUENCES, remainder, stays } from "../../components/study/hands/top-filters/settle.ts";
import { along, at as heightAt, roads, walk, type Pair } from "../../components/study/hands/top-limits/climb.ts";
import { far, rim, room, type Traveller } from "../../components/study/hands/top-limits/balls.ts";
import { preimage, value, type Curve } from "../../components/study/hands/top-limits/preimage.ts";
import { TURN, above, halve, length } from "../../components/study/hands/top-net/polygon.ts";
import { left, next as further } from "../../components/study/hands/top-separation/cover.ts";
import { agree, at as valueAt, onlyValue, sameGerm } from "../../components/study/hands/top-sheaves/germs.ts";
import { FIELDS, SECTORS, differences, written } from "../../components/study/hands/top-sheaves/lamp.ts";
import { flip, repair, wrong } from "../../components/study/hands/top-sheaves/marks.ts";
import { EDGES, TRIANGLES, group, sides } from "../../components/study/hands/top-sheaves/pattern.ts";
import { average, depth, table, turns, weights, type Ends } from "../../components/study/hands/top-sheaves/weights.ts";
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

test("balls in balls: the room is the largest that fits, by points of the rim", () => {
  const all: Traveller[] = ["crow", "taxi", "king"];
  for (const outer of all) for (const inner of all) for (let x = -0.9; x <= 1; x += 0.23) for (let y = -0.9; y <= 1; y += 0.19) {
    const s = room(outer, inner, 1, x, y);
    assert.equal(s > 0, far(outer, x, y) < 1);
    if (s <= 0) continue;
    const reach = (t: number) => Math.max(...rim(inner, t).flatMap((p, i, r) => upTo(8).map((k) => [p[0] + ((r[(i + 1) % r.length][0] - p[0]) * k) / 8, p[1] + ((r[(i + 1) % r.length][1] - p[1]) * k) / 8])).map(([u, v]) => far(outer, x + u, y + v)));
    assert.ok(reach(s) <= 1 + 1e-9 && reach(s * 1.02) > 1, `${outer} ${inner} ${x} ${y}`);
  }
});

test("what a curve sends between two heights: the intervals agree with the values, and only a torn curve keeps an end", () => {
  let seed = 11;
  const next = (n: number) => (seed = (seed * 16807) % 2147483647) % n;
  for (let i = 0; i < 4000; i++) {
    const c: Curve = { at: upTo(5).map(() => next(9) - 4), after: next(9) - 4, torn: i % 2 === 0 };
    const lo = next(8) - 4;
    const hi = lo + 1 + next(4);
    const all = preimage(c, lo, hi);
    for (let x = -0.5; x <= 4.5; x += 0.0625) {
      const v = value(c, x);
      const said = all.some((p) => (p.from < x || (p.first && p.from === x)) && (x < p.to || (p.last && p.to === x)));
      if (Math.min(Math.abs(v - lo), Math.abs(v - hi)) > 1e-9 || Number.isInteger(x)) assert.equal(said, lo < v && v < hi, JSON.stringify([c, lo, hi, x, all]));
    }
    const closed = all.filter((p) => p.first || p.last);
    // An end that belongs to an interval stands at the tear, and there the curve leaves.
    for (const p of closed) assert.ok(c.torn && !p.first && p.to === 2 && !(lo < c.after && c.after < hi));
    if (c.torn && lo < c.at[2] && c.at[2] < hi && (c.after < lo || c.after > hi)) assert.equal(closed.length, 1);
  }
});

test("a cover of the set K: what is left, by sample points, and halving from the right ends exactly if K has a first point", () => {
  for (const a of [0, 0.1, 0.5, 1])
    for (const chosen of subsets([0.2, 0.4, 0.6, 1, 1.5, 2].filter((y) => y >= a))) {
      const l = left(a, chosen);
      for (let i = 1; i <= 400; i++) {
        const x = i / 200;
        if (x < a) continue;
        const free = !chosen.some((y) => y / 2 < x && x < 1.5 * y);
        assert.equal(l.some(([p, q]) => p <= x + 1e-9 && x <= q + 1e-9 && !(chosen.some((y) => y / 2 < x && x < 1.5 * y))), free, `${a} ${chosen} ${x} ${JSON.stringify(l)}`);
      }
      assert.equal(l.length === 0, upTo(4001).every((i) => i / 2000 < a || i === 0 || chosen.some((y) => y / 2 < i / 2000 && i / 2000 < 1.5 * y)));
    }
  for (const a of [0, 0.1, 0.5, 1]) {
    const c: number[] = [];
    for (let y = further(a, c); y !== null && c.length < 40; y = further(a, c)) c.push(y);
    assert.equal(c.length < 40, a > 0);
  }
});

test("polygons in a circle: more corners are never shorter, and those above cannot pass their bound", () => {
  const near = (x: number, y: number) => assert.ok(Math.abs(x - y) < 1e-9, `${x} ${y}`);
  near(length([0, 0.25, 0.5, 0.75]), 4 * Math.SQRT2);
  near(length([0.1, 0.6]), 4);
  near(length([0.3]), 0);
  near(above([0, 0.5]), Math.PI + 2);
  for (const first of [[0.1], [0.2, 0.9], [0.1, 0.45, 0.7], [0, 0.3, 0.5, 0.6]]) {
    let [all, up] = [first, first];
    const bound = above(first);
    for (let i = 0; i < 12; i++) {
      const [a, u] = [halve(all, false), halve(up, true)];
      assert.ok(length(a) >= length(all) - 1e-9 && length(u) >= length(up) - 1e-9 && length(u) <= bound + 1e-9);
      [all, up] = [a, u];
    }
    assert.ok(TURN - length(all) < 1e-4);
    // With the two ends of the upper half as corners the bound is reached.
    let full = [...new Set([...first, 0, 0.5])];
    for (let i = 0; i < 12; i++) full = halve(full, true);
    assert.ok(Math.abs(bound - length(full)) < 1e-4);
  }
});

test("the price of open sets: more of them, more maps out and fewer maps in", () => {
  const all = subsets(upTo(8)).filter(isTopology);
  assert.equal(all.length, 29);
  const lamp = [[], [1], [0, 1]];
  for (const open of all) {
    const inside = (places: number[], u: number) => places.flatMap((x, i) => (u & (1 << x) ? [i] : []));
    const maps = upTo(3).flatMap((a) => upTo(3).map((b) => [a, b]));
    assert.deepEqual(into(open), maps.filter((m) => open.every((u) => lamp.some((v) => v.join() === inside(m, u).join()))));
    for (const finer of all) if (open.every((u) => finer.includes(u))) assert.ok(into(finer).length <= into(open).length);
    assert.equal(into(open).length === 3, open.length === 8);
  }
});

test("orbits of shifts: the distance of two orbits, and the room that is always left or never", () => {
  for (const n of upTo(12).map((i) => i + 1))
    for (const x of [0, 137, UNIT / 10, 9000])
      for (const y of [0, 4620, 12345, UNIT / 3, -777]) {
        const [a, b] = [shifted(x, n, -2 * UNIT, 2 * UNIT), shifted(y, n, -2 * UNIT, 2 * UNIT)];
        const least = Math.min(...a.flatMap((p) => b.map((q) => Math.abs(p - q))));
        assert.equal(apart(x, y, n), least);
        assert.ok(least / 2 <= UNIT / (4 * n));
        assert.equal(least === 0, Number.isInteger(((x - y) * n) / UNIT));
      }
});

test("gates: the bound is right for the first thousand entries, and 0 if they leave no room", () => {
  MAPS.forEach(({ c }, m) =>
    GATES.forEach(({ w }, g) => {
      const quotient = (n: number) => w(n) / c(n);
      for (const k of [1, 2, 5, 12]) assert.ok(Math.abs(bound(m, g, k) - Math.min(...upTo(k).map((i) => quotient(i + 1)))) < 1e-12);
      const least = Math.min(...upTo(1000).map((i) => quotient(i + 1)));
      if (bound(m, g, Infinity) === 0) assert.ok(least <= 1e-3);
      else assert.equal(bound(m, g, Infinity), least);
    }),
  );
});

test("glued intervals: a function fits exactly if it has the same value at all glued points", () => {
  const values = [0, 1, 2.5];
  const grid = upTo(41).map((i) => i / 40);
  for (const a of values) for (const b of values) for (const c of values) for (const d of values) for (const e of values)
    for (const how of [0, 1, 2]) {
      const f = [a, b, c, d, e];
      const fits = (g: number[]) => grid.every((s) => grid.every((t) => !glued(s, t, how) || Math.abs(height(g, s) - height(g, t)) < 1e-9));
      assert.equal(clash(f, how) === null, fits(f));
      assert.ok(fits(fitted(f, how)));
    }
});

test("two climbers: whatever the mountain, the walk ends on the summit and nobody breaks the promise", () => {
  const heights = [0.25, 0.75, 1, 1.5, 2, 2.75];
  for (const a of heights) for (const b of heights) for (const c of heights) for (const d of heights) {
    if (a === b || c === d) continue;
    const [f, g] = [[0, a, b, 3], [0, c, d, 3]];
    const way = walk(f, g);
    assert.deepEqual(way.at(-1)!.map((v) => Math.round(v * 1e6) / 1e6), [3, 3]);
    for (const [p, q] of roads(f, g)) for (const u of [0, 0.3, 1]) {
      const [s, t]: Pair = [p[0] + (q[0] - p[0]) * u, p[1] + (q[1] - p[1]) * u];
      assert.ok(Math.abs(heightAt(f, s) - heightAt(g, t)) < 1e-9);
    }
    for (const u of upTo(11)) {
      const [s, t] = along(way, f, u / 10);
      assert.ok(Math.abs(heightAt(f, s) - heightAt(g, t)) < 1e-9);
    }
  }
  // The mountain of the text: each climber turns round twice.
  assert.equal(walk([0, 2, 1, 3], [0, 1.5, 0.5, 3]).length, 6);
});

test("decided places: the limit of a repeating sequence is its value on the large class, sums included", () => {
  const verdicts: Verdict[] = [null, 0, 1].flatMap((two) => [null, 0, 1, 2].map((three) => ({ two, three })));
  const [a, b] = [[1, 3, 1, 3, 1, 2], [0, 2, 4, 1, 1, 0]];
  for (const v of verdicts) {
    assert.equal(undecided(v).length, (v.two === null ? 2 : 1) * (v.three === null ? 3 : 1));
    const [la, lb] = [limit(v, a), limit(v, b)];
    if (la === null || lb === null) continue;
    assert.equal(limit(v, a.map((x, i) => x + b[i])), la + lb);
    assert.equal(limit(v, a.map((x, i) => x * b[i])), la * lb);
    // Moved by one place, a sequence takes the values of the next class.
    assert.equal(limit(v, a, 1), limit(v, [...a.slice(1), a[0]]));
  }
});

test("remainders: the sums of factorials settle down for every k, the plain numbers for k = 1 only", () => {
  for (const k of upTo(40).map((i) => i + 1)) {
    const from = SEQUENCES.map((_, i) => stays(i, k));
    for (const i of [0, 1]) assert.ok(from[i] !== null && from[i]! <= Math.max(1, k - 1));
    assert.equal(remainder(SEQUENCES[1].all(60).at(-1)! + 1n, k), 0);
    assert.equal(from[2] !== null, k === 1);
    assert.equal(from[3] !== null, Number.isInteger(Math.log2(k)));
  }
});

test("close enough: a set of the family that works exists for the limit and for no other number", () => {
  const sizes = [0.05, 0.1, 0.2, 0.4, 1, 3, 6];
  FAMILIES.forEach(({ has, limit: y }, which) => {
    for (const r of [0.05, 0.5, 2]) {
      const bad = outside(which, r, 0.9, 1.1);
      if (bad !== null) assert.ok(has(bad, r) && !(0.9 < swing(bad) && swing(bad) < 1.1));
    }
    for (const c of upTo(49).map((i) => i / 20)) {
      const works = [0.2, 0.02].every((e) => [...sizes, 60, 0.001].some((r) => outside(which, r, c - e, c + e) === null));
      assert.equal(works, c === y, `${which} ${c}`);
    }
  });
});

test("coming back: cluster points are those to whose smallest neighbourhoods one returns", () => {
  TERMS.forEach(({ at, clusters, limit: l }, which) => {
    for (const x of upTo(81).map((i) => i / 20 - 2)) {
      const back = [1, 40, 1000].every((i) => returns(which, i, x - 0.02, x + 0.02) !== null);
      assert.equal(back, clusters(x), `${which} ${x}`);
      if (clusters(x)) assert.equal(returns(which, 1000, x - 0.02, x + 0.02, false) === null, l === x);
    }
    assert.deepEqual([at(1), at(2)].map((v) => Math.round(v * 100) / 100), [[-2, 1.5], [0.5, 0.33], [1, 0.5], [1, 0.5]][which]);
  });
});

test("sums without an order: the reach of further terms, and its bound for p > 1", () => {
  for (const p of [0.5, 1, 1.1, 2, 3])
    for (const signs of [true, false])
      for (const m of [1, 8, 40]) {
        const { sum, up, down } = reach(p, signs, m, 1000);
        const tail = upTo(1000).map((i) => term(m + 1 + i, p, signs));
        assert.ok(Math.abs(sum - upTo(m).reduce((s, i) => s + term(i + 1, p, signs), 0)) < 1e-12);
        assert.ok(Math.abs(up + down - tail.reduce((a, b) => a + b, 0)) < 1e-9);
        if (p > 1) assert.ok(up - down < m ** (1 - p) / (p - 1));
        else assert.ok(reach(p, signs, m, 100000).up > up + 1);
      }
});

test("the friends at the lamp: added turns do not change c01 + c12 - c02", () => {
  FIELDS.forEach((field, which) => {
    assert.ok(Math.abs(field.lift(300) - field.lift(-60) - 360 * field.turns) < 1e-9);
    const all = [-2, -1, 0, 1, 2];
    let fits = 0;
    for (const n0 of all) for (const n1 of all) for (const n2 of all) {
      const [p, q, r] = differences(which, [n0, n1, n2]);
      assert.equal(p + q - r + field.turns, 0);
      if (!p && !q && !r) fits++;
    }
    assert.equal(fits > 0, field.turns === 0);
    // On a whole joint, and not only at its middle, the difference is the same number of turns.
    for (const t of [46, 60, 74]) assert.ok(Math.abs(written(which, [1, 0, 0], 1, t) - written(which, [1, 0, 0], 0, t) + 360) < 1e-9);
  });
  assert.deepEqual(differences(0, [0, 0, 0]), [0, 0, 1]);
  assert.deepEqual(SECTORS.map(([a, b]) => b - a), [150, 150, 150]);
});

test("patterns: the group of a graph, of filled triangles, and of the tetrahedron", () => {
  const on = (list: number[][]) => EDGES.map((e) => list.some((l) => l.join() === e.join()));
  const three = on([[0, 1], [1, 2], [0, 2]]);
  assert.equal(group(three, []).left, 1);
  assert.equal(group(three, [[0, 1, 2]]).left, 0);
  const four = on(EDGES.filter(([, j]) => j < 4));
  assert.equal(group(four, []).left, 3);
  assert.deepEqual(group(four, TRIANGLES.filter(([, , k]) => k < 4)), { edges: 6, zero: 3, bound: 3, left: 0 });
  assert.deepEqual(group(EDGES.map(() => true), TRIANGLES), { edges: 10, zero: 4, bound: 6, left: 0 });
  // Compared with a count over the field with two elements, which gives the same numbers for patterns on five points.
  for (let m = 0; m < 1024; m += 7) {
    const now = EDGES.map((_, e) => Boolean(m & (1 << e)));
    const can = TRIANGLES.filter((t) => sides(t).every((e) => now[e])).filter((_, i) => i % 3 !== 1);
    let [cocycles, corrections] = [0, new Set<number>()];
    for (let d = 0; d < 1024; d++) if (!(d & ~m) && can.every((t) => sides(t).reduce((s, e) => s ^ ((d >> e) & 1), 0) === 0)) cocycles++;
    for (let h = 0; h < 32; h++) corrections.add(EDGES.reduce((s, [i, j], e) => s | (now[e] && ((h >> i) ^ (h >> j)) & 1 ? 1 << e : 0), 0));
    assert.equal(2 ** group(now, can).left, cocycles / corrections.size);
  }
});

test("averages over arcs: weights vanish near the ends, and the differences are the table", () => {
  for (const ends of [[45, 75, 165, 195, 285, 315], [12, 100, 112, 300, 312, 330]] as Ends[])
    for (const c of [[0, 0, 1], [2, -1, 0], [1, 1, 2]]) {
      for (let x = 0; x <= 360; x++) {
        const [a, w] = [depth(ends, x), weights(ends, x)];
        const inside = [0, 1, 2].filter((i) => a[i] > 0);
        assert.ok(inside.length === 1 || inside.length === 2);
        assert.ok(Math.abs(w.reduce((s, v) => s + v, 0) - 1) < 1e-12);
        a.forEach((v, i) => v < 1e-9 && assert.equal(w[i], 0));
        if (inside.length === 2) assert.ok(Math.abs(average(ends, c, inside[1], x) - average(ends, c, inside[0], x) - table(c)[inside[0]][inside[1]]) < 1e-9);
      }
      // Follow one angle around the ring: along arc 0, then 1, then 2, and back to arc 0.
      const g = (i: number, x: number) => average(ends, c, i, x);
      const j = [(ends[0] + ends[1]) / 2, (ends[2] + ends[3]) / 2, (ends[4] + ends[5]) / 2];
      const way = g(0, j[0]) - g(0, 0) + (g(1, j[1]) - g(1, j[0])) + (g(2, j[2]) - g(2, j[1])) + (g(0, 360) - g(0, j[2]));
      assert.ok(Math.abs(way - turns(c)) < 1e-9);
    }
});

test("germs: the same on open intervals, and the value alone at their ends and at crossings", () => {
  const f = [1, 1, 3, 2, 2, 3, 1, 1, 2];
  const g = [3, 2, 3, 2, 2, 1, 2, 1, 3];
  assert.deepEqual(agree(f, g), [[2, 4]]);
  const points = onlyValue(f, g);
  assert.deepEqual(points.filter(Number.isInteger), [2, 4, 7]);
  points.forEach((p) => assert.ok(Math.abs(valueAt(f, p) - valueAt(g, p)) < 1e-9 && !sameGerm(f, g, p)));
  for (let x = 0.5; x < 8; x += 0.5) {
    const near = [-1e-4, 0, 1e-4].every((h) => Math.abs(valueAt(f, x + h) - valueAt(g, x + h)) < 1e-9);
    assert.equal(sameGerm(f, g, x), near);
    assert.equal(sameGerm(f, g, x), agree(f, g).some(([p, q]) => p < x && x < q));
  }
  assert.deepEqual([agree(f, f), onlyValue(f, f)], [[[0, 8]], []]);
});

test("a ring of strips: turning keeps even and odd, and leaves two ways", () => {
  for (const n of [3, 4, 5, 6]) {
    const all = upTo(2 ** n).map((m) => upTo(n).map((i) => Boolean(m & (1 << i))));
    for (const fits of all) {
      upTo(n).forEach((i) => assert.equal(wrong(flip(fits, i)) % 2, wrong(fits) % 2));
      const { turned, now } = repair(fits);
      assert.equal(wrong(now), wrong(fits) % 2);
      assert.deepEqual(turned.reduce(flip, fits), now);
      assert.ok(now.slice(0, -1).every(Boolean));
    }
    assert.equal(all.filter((s) => wrong(s) % 2).length, 2 ** (n - 1));
  }
});

test("points from a list of sets: V_n is what the sets have in common, and only there do the points have to arrive", () => {
  const steps = (lo: number, hi: number) => upTo(Math.round((hi - lo) * 20) + 1).map((i) => Math.round((lo + i / 20) * 20) / 20);
  for (let n = 1; n < 40; n++) assert.equal(radius(n, true), Math.min(...upTo(n).map((i) => radius(i + 1, false))));
  for (const e of steps(0.05, 1)) {
    const m = inside(e);
    assert.ok(radius(m, true) <= e && (m === 1 || radius(m - 1, true) > e));
    for (const p of steps(-0.95, 0.95))
      for (const q of steps(-0.95, 0.95))
        for (const common of [true, false]) {
          const from = settled([p, q], e, common);
          const out = upTo(200).map((i) => i + 1).filter((n) => Math.abs(point(n, [p, q], common)) >= e);
          if (from === null) assert.ok(!common && out.length >= 100);
          else assert.equal(from, (out.at(-1) ?? 0) + 1);
          if (common) assert.ok(from !== null && from <= m);
        }
  }
});
