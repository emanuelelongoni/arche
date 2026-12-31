import assert from "node:assert/strict";
import test from "node:test";
import { bent, roots } from "../../components/study/hands/top-compact/bent.ts";
import { gaps, type Stretch } from "../../components/study/hands/top-compact/gaps.ts";
import { shadow, solutions, value, type Condition } from "../../components/study/hands/top-compact/lights.ts";
import { helper, ofPoint, room } from "../../components/study/hands/top-compact/room.ts";
import { rows } from "../../components/study/hands/top-compact/sorted.ts";
import { EDGES, POINTS, clashes } from "../../components/study/hands/top-compact/spindle.ts";
import { edge, enough, rest, start, type Edges } from "../../components/study/hands/top-compact/tails.ts";
import { at, corners, digits } from "../../components/study/hands/top-compact/walk.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`);

test("the room of a point is the least upper bound of its margins, possibly infinite", () => {
  for (const zero of [true, false])
    for (const thin of [true, false]) {
      const k = { zero, thin };
      const margin = (y: number, c: number) => {
        const [lo, hi] = ofPoint(k, c);
        // Without 0 a set from 0 to beyond 1 is the whole space, and then every number is a margin.
        if (!zero && lo === 0 && hi > 1) return Infinity;
        return y > lo && (hi > 1 || y < hi) ? Math.min(y - lo, hi > 1 ? Infinity : hi - y) : 0;
      };
      for (let i = zero ? 0 : 1; i <= 100; i++) {
        const y = i / 100;
        let best = zero ? margin(y, 0) : 0;
        for (let j = 1; j <= 2000; j++) best = Math.max(best, margin(y, j / 2000));
        if (best === Infinity) {
          assert.equal(room(k, y), Infinity);
          assert.equal(margin(y, helper(k, y)), Infinity);
          continue;
        }
        assert.ok(best <= room(k, y) + 1e-9 && best >= room(k, y) - 2e-3, `${JSON.stringify(k)} ${y}`);
        // The named set gives the whole room, except beyond 5/8 for the thin sets, where no set does.
        const got = margin(y, helper(k, y));
        if (thin && y > 0.625) assert.ok(got > 0 && got < room(k, y));
        else near(got, room(k, y));
      }
    }
});

test("the shadow consists of the parameters with an allowed solution", () => {
  for (const c of ["inverse", "square", "inverse square", "quadratic"] as Condition[])
    for (const B of [1, 2, 5, 10, Infinity])
      for (let i = -200; i <= 200; i++) {
        const a = i / 100;
        const xs = solutions(c, a);
        for (const x of xs) near(value(c, x)!, a, 1e-9);
        const lit = shadow(c, B).some(([[p, inP], [q, inQ]]) => (a > p + 1e-12 || (inP && a >= p - 1e-12)) && (a < q - 1e-12 || (inQ && a <= q + 1e-12)));
        assert.equal(xs.some((x) => Math.abs(x) <= B + 1e-9), lit, `${c}, bound ${B}, a = ${a}`);
      }
});

test("the first edges and the rest make up the whole box", () => {
  for (const e of ["halves", "one over n"] as Edges[]) {
    for (let N = 0; N < 30; N++) near(start(e, N) ** 2 + rest(e, N) ** 2, rest(e, 0) ** 2, 1e-9);
    for (const eps of [1, 0.5, 0.2]) {
      const N = enough(e, eps);
      assert.ok(rest(e, N) < eps / 2 && (N === 0 || rest(e, N - 1) >= eps / 2));
    }
  }
  near(edge("one over root n", 9), 1 / 3);
  assert.equal(enough("one over root n", 1), -1);
});

test("what the stretches leave out", () => {
  const some: Stretch[] = [[-1, 30], [30, 60], [55, 101], [20, 45], [0, 100], [70, 80]];
  for (let code = 0; code < 1 << some.length; code++) {
    const all = some.filter((_, i) => code & (1 << i));
    const left = gaps(all);
    for (let i = 0; i <= 400; i++) {
      const t = i / 4;
      assert.equal(left.some(([a, b]) => a <= t && t <= b), !all.some(([a, b]) => a < t && t < b), `${JSON.stringify(all)} ${t}`);
    }
  }
});

test("seven points: eleven pairs at distance 1, three colours never enough, four are", () => {
  for (let i = 0; i < 7; i++)
    for (let j = i + 1; j < 7; j++) {
      const d = Math.hypot(POINTS[i][0] - POINTS[j][0], POINTS[i][1] - POINTS[j][1]);
      assert.equal(Math.abs(d - 1) < 1e-9, EDGES.some(([a, b]) => Math.min(a, b) === i && Math.max(a, b) === j));
    }
  const good = (colours: number) => {
    let n = 0;
    for (let code = 0; code < colours ** 7; code++) if (!clashes(POINTS.map((_, i) => Math.floor(code / colours ** i) % colours)).length) n++;
    return n;
  };
  assert.equal(good(3), 0);
  assert.ok(good(4) > 0);
});

test("the second solution walks over the top of the circle", () => {
  let last: [number, number] | null = null;
  for (let i = -250; i <= 250; i++) {
    const e = i / 1000;
    const xs = roots(e);
    for (const x of xs) {
      if (Number.isFinite(x)) near((e * x * x - x + 1) / Math.max(1, x), 0, 1e-9);
      const [a, h] = bent(x, 0.2);
      near(a * a + (h - 0.5) ** 2, 0.25, 1e-9);
    }
    const now = bent(xs[1], 0.2);
    if (last) assert.ok(Math.hypot(now[0] - last[0], now[1] - last[1]) < 0.03);
    last = now;
  }
  assert.deepEqual(roots(0), [1, Infinity]);
});

test("each list of answers that occurs for ever needs one new point", () => {
  const need = (asked: number[]) => rows(asked, 100).filter((r) => r.endless).length;
  assert.deepEqual([[], [0], [0, 1], [0, 1, 2], [3], [0, 3], [0, 1, 2, 3]].map(need), [1, 2, 4, 8, 1, 2, 8]);
  for (const r of rows([0, 1, 2, 3], 700)) assert.equal(r.endless, r.key[3] === "0");
});

test("the walk is where its digits say, and it does not jump", () => {
  const where: [number, number, number, number][] = [[0, 1, 0, 0], [1, 9, 1 / 2, 1 / 2], [2, 9, 0, 1 / 2], [1, 4, 0, 1], [3, 10, 1 / 3, 2 / 3], [1, 3, 1 / 2, 1], [1, 2, 1 / 2, 1 / 2], [5, 9, 1 / 2, 1 / 3], [2, 3, 1 / 2, 0], [3, 4, 1, 0], [7, 9, 1, 1 / 2], [8, 9, 1 / 2, 1 / 2], [1, 1, 1, 1], [1, 13, 2 / 7, 1 / 7], [7, 10, 2 / 3, 1 / 3], [1, 6, 1 / 4, 1 / 2], [11, 36, 1 / 2, 1 / 2], [25, 36, 1 / 2, 1 / 2], [1, 12, 1 / 2, 0]];
  for (const [p, q, x, y] of where) {
    near(at(p, q).place[0], x, 1e-5);
    near(at(p, q).place[1], y, 1e-5);
  }
  assert.deepEqual(digits(1, 3, 4), [0, 2, 2, 2]);
  assert.deepEqual(digits(1, 4, 4), [0, 2, 0, 2]);
  for (const n of [1, 2, 4]) for (const c of corners(n)) at(c.t, 3 ** n).place.forEach((v, i) => near(v, c.place[i], 1e-5));
  // Times nearer than 1/9 ** n have places that are nearer than twice the side of a square of stage n, in each coordinate.
  for (let i = 0; i < 6561; i++) at(i, 6561).place.forEach((v, k) => assert.ok(Math.abs(v - at(i + 1, 6561).place[k]) <= 2 ** -3));
});

test("a row of numbers goes as far as it is asked to", () => {
  assert.deepEqual(rows([], 1001).map((r) => r.ns.length), [1001]);
  assert.deepEqual(rows([], 700).map((r) => r.ns.length), [700]);
});
