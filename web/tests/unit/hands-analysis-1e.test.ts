import assert from "node:assert/strict";
import test from "node:test";
import { ROWS, share } from "../../components/study/hands/ana-exchange/pace.ts";
import { entry, goal, heap, lasts, piece, rest, takes } from "../../components/study/hands/ana-exchange/tables.ts";
import { GAPS, height, long, off, quotient, steep, zigzag, type P } from "../../components/study/hands/ana-exchange/ways.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i + 1);

test("a way in small copies keeps its length and comes close to the diagonal", () => {
  for (let i = 0; i <= 20; i++)
    for (let j = 0; j <= 20; j++) {
      const p: P = [i / 20, j / 20];
      assert.ok(long(p) >= Math.SQRT2 - 1e-9 && long(p) <= 2 + 1e-9);
      for (const n of [1, 2, 8]) {
        const z = zigzag(p, n);
        near(z.slice(1).reduce((s, q, k) => s + Math.hypot(q[0] - z[k][0], q[1] - z[k][1]), 0), long(p));
        near(Math.max(...z.map(([x, y]) => Math.abs(y - x) / Math.SQRT2)), off(p) / n);
      }
    }
});

test("waves: height and slope by the definition", () => {
  for (const p of [0.5, 1, 2])
    for (const q of [0, 0.5, 1, 3])
      for (const n of [1, 4, 9]) {
        const f = (x: number) => Math.sin(n ** q * x) / n ** p;
        near(f(1e-9) / 1e-9, steep(p, q, n), 1e-5 * steep(p, q, n));
        for (let x = 0; x < 6; x += 0.1) assert.ok(Math.abs(f(x)) <= height(p, n) + 1e-12);
      }
});

test("a bound for the slopes is a bound for all quotients, a bound for the heights is not", () => {
  const worst = GAPS.map(({ d }) => {
    let most = 0;
    for (let i = 0; i <= 80; i++) for (let j = 0; j <= 80; j++) if (i !== j) most = Math.max(most, Math.abs(quotient(d, i / 20, j / 20)));
    return most;
  });
  for (const { d } of GAPS) for (let x = 0; x <= 4; x += 0.01) assert.ok(Math.abs(d(x)) <= 0.3);
  assert.ok(worst[0] <= 0.3 && worst[1] > 2 && worst[1] <= GAPS[1].most);
});

test("a piece of the table of coins is worth 1 if it is at least as high as wide", () => {
  for (const m of upTo(12))
    for (const n of upTo(12)) {
      assert.equal(piece(m, n, false).worth, m >= n ? 1 : 0);
      const a = piece(m, n, true);
      // Whoever has more than this piece differs from it by no more than what lies outside.
      for (const [r, c] of [[m + 1, n], [m, n + 1], [m + 9, n], [m + 5, n + 7]]) assert.ok(Math.abs(piece(r, c, true).worth - a.worth) <= 2 - a.sizes);
    }
  assert.equal(entry(3, 4, true), -1 / 8);
  near(piece(40, 41, true).sizes, 2, 1e-11);
});

test("the staircase has the same area by rows and by columns", () => {
  for (const h of [0.2, 0.5, 0.9]) {
    const ns = upTo(400);
    near(ns.reduce((s, n) => s + n * lasts(h, n), 0), 1 / h);
    near(ns.reduce((s, k) => s + takes(h, k), 0), 1 / h);
    for (const k of upTo(20)) near(ns.filter((n) => n >= k).reduce((s, n) => s + lasts(h, n), 0), takes(h, k));
  }
});

test("the heaps make up the power, and stay under the ceiling", () => {
  for (let x = -4; x <= 4; x += 0.5)
    for (const n of [1, 2, 7, 40, 100]) {
      const ks = Array.from({ length: n + 1 }, (_, k) => k);
      near(ks.reduce((s, k) => s + heap(n, k, x), 0), (1 + x / n) ** n, 1e-8);
      for (const k of ks) {
        assert.ok(Math.abs(heap(n, k, x)) <= goal(k, Math.abs(x)) + 1e-12);
        assert.ok(Math.abs(heap(n + 1, k, x)) >= Math.abs(heap(n, k, x)) - 1e-12);
      }
    }
});

test("how long one must wait at each place, and whether one number serves for all", () => {
  for (const r of ROWS)
    for (let e = 1; e <= 9; e++) {
      const eps = e / 10;
      const last = r.name.startsWith("x") ? 99 : 100;
      for (let i = 0; i <= last; i++) {
        const [x, N] = [i / 100, r.here(i / 100, eps)];
        for (let n = N; n < N + 300; n++) assert.ok(r.f(n, x) < eps && r.low(n, x, eps), `${r.name} ${x} ${eps} ${n}`);
        if (N > 2) assert.ok(r.f(N - 1, x) >= eps - 1e-9 && !r.low(N - 1, x, eps), `${r.name} ${x} ${eps} ${N}`);
        if (r.all) assert.ok(N <= r.all(eps));
      }
      if (r.all) for (let i = 0; i <= 1000; i++) assert.ok(r.f(r.all(eps), i / 1000) < eps);
      // The place to run to, as the page prints it.
      for (const n of [10, 1000]) {
        const [at, value] = r.run(n);
        const x = at.includes("/") ? 1 / n : Number(at);
        near(r.f(n, x), value, 0.01);
      }
    }
  assert.deepEqual(share(1024, 3072), [1, 4]);
});

test("the upper border of the strip does not count", () => {
  const [tents, sunk] = ROWS;
  // The value is exactly 0.1 there, though the calculation with fractions gives a little less.
  assert.ok(!tents.low(38, 0.05, 0.1) && tents.low(39, 0.05, 0.1));
  assert.ok(!sunk.low(8, 0.2, 0.1) && sunk.low(9, 0.2, 0.1));
});

test("the strips after a number, by rows and by columns", () => {
  const all = upTo(2000);
  for (let t = 2; t <= 9; t++)
    for (const i of [1, 4, 12]) {
      const late = all.filter((k) => k > i);
      near(rest(t / 10, i, true), late.reduce((s, k) => s + k * lasts(t / 10, k), 0));
      near(rest(t / 10, i, false), late.reduce((s, k) => s + takes(t / 10, k), 0));
    }
});

test("the heaps after number 10 are no farther from their limits than an earlier one", () => {
  const far = (n: number, k: number, x: number) => Math.abs(goal(k, x) - heap(n, k, x));
  for (let x = -4; x <= 4; x += 0.5) for (let n = 1; n <= 100; n++) for (let k = 11; k <= 40; k++) assert.ok(far(n, k, x) <= far(n, 2, x) + 1e-12);
});
