import assert from "node:assert/strict";
import test from "node:test";
import { gcd } from "../../components/study/hands/numbers.ts";
import { ALL, CLOCKS, back, clashes, divisors, factorial, hours, lost, mod, onLine, prime, refuted, same, shared, stopped, turn, turns, type Place } from "../../components/study/hands/mod-scalars/hours.ts";
import { commute, commuting, made, one, reduced, span, times, type Matrix } from "../../components/study/hands/mod-scalars/matrices.ts";

test("values on the clocks fit together exactly if one integer has them all", () => {
  const values = CLOCKS.reduce<number[][]>((all, n) => all.flatMap((r) => hours(n).map((h) => [...r, h])), [[]]);
  let fitting = 0;
  for (const r of values) {
    const x = same(r);
    assert.equal(clashes(r).length === 0, x >= 0);
    if (x >= 0) fitting++;
  }
  assert.equal(fitting, ALL);
  assert.ok(CLOCKS.every((n) => ALL % n === 0));
});

test("each integer is refuted by one of the clocks with m! hours, but −1 serves the other sum", () => {
  assert.deepEqual([3, 4, 5, 6].map((m) => stopped(m, false)), [4, 10, 34, 154]);
  for (let x = -30; x <= 999; x++) assert.ok(refuted(x, false, 8) > 0);
  assert.equal(refuted(874, false, 8), 8);
  for (let m = 1; m <= 8; m++) assert.equal(stopped(m, true), factorial(m) - 1);
  assert.equal(refuted(-1, true, 8), 0);
  for (let x = -30; x <= 999; x++) assert.equal(refuted(x, true, 8) === 0, x === -1);
});

test("lost hours and culprits", () => {
  for (let m = 1; m <= 12; m++)
    for (let n = 1; n <= 12; n++) {
      const pairs = hours(n).flatMap((x) => hours(m).flatMap((k) => (m * x === n * k ? [{ x, k }] : [])));
      assert.deepEqual(lost(m, n), pairs);
      assert.deepEqual(pairs.map((p) => p.x), hours(n).filter((x) => mod(m * x, n) === 0));
      assert.deepEqual(pairs.map((p) => p.k), hours(m).filter((k) => mod(n * k, m) === 0));
    }
});

test("quarter turns on a clock and in the room made for them", () => {
  for (let n = 1; n <= 13; n++) {
    const places = hours(n * n).map((k): Place => [k % n, Math.floor(k / n)]);
    const c = turns(n);
    assert.ok(c.length <= 2);
    for (const p of places) {
      assert.deepEqual(turn(turn(p, n), n), [mod(-p[0], n), mod(-p[1], n)]);
      for (const d of c) assert.equal(onLine(p, d, n), turn(p, n).join() === [mod(d * p[0], n), mod(d * p[1], n)].join());
    }
    if (c.length === 2) {
      const both = places.filter((p) => c.every((d) => onLine(p, d, n)));
      assert.equal(both.length, shared(c[0], c[1], n));
      const [dark, green] = c.map((d) => places.filter((p) => onLine(p, d, n)));
      const sums = new Set(dark.flatMap((p) => green.map((q) => [mod(p[0] + q[0], n), mod(p[1] + q[1], n)].join())));
      assert.equal(sums.size, (n * n) / both.length);
      assert.ok(both.length === 1 || mod((c[0] - c[1]) * (n / both.length), n) === 0);
    }
    if (n > 1 && !c.length) {
      // One may divide by everything except 0 exactly if n is prime.
      const invertible = places.filter(([a, b]) => gcd(a * a + b * b, n) === 1).length;
      assert.equal(invertible === n * n - 1, prime(n), `${n}`);
    }
  }
});

test("the way back from a small clock", () => {
  for (let n = 1; n <= 24; n++)
    for (const m of divisors(n)) {
      const l = n / m;
      const ways = hours(n).filter((h) => mod(h, m) === mod(1, m) && mod(m * h, n) === 0);
      assert.ok(ways.length <= 1);
      assert.equal(back(n, m), ways[0] ?? -1);
      assert.equal(ways.length === 1, gcd(l, m) === 1);
      if (ways.length) assert.equal(mod(ways[0] ** 2, n), ways[0]);
      assert.deepEqual(hours(n).filter((h) => h % l === 0), hours(n).filter((h) => mod(m * h, n) === 0));
    }
});

const all = (k: number): Matrix[] => hours(k).reduce<Matrix[]>((a) => a.flatMap((m) => [0, 1, 2].map((v) => [...m, v])), [[]]);
const key = (ms: Matrix[]) => ms.map((m) => m.join("")).sort().join();

test("what commutes with all that commutes with a matrix are its polynomials", () => {
  // Every eleventh of the matrices with three rows, and for a few of them a count by hand.
  all(9).forEach((t, i) => {
    if (i % 11) return;
    const sheet = commuting([t], 3);
    const back = commuting(sheet, 3);
    const powers = reduced([one(3), t, times(t, t)]);
    assert.deepEqual(reduced(back), powers);
    if (i % 1100 === 0) assert.equal(all(9).filter((b) => commute(t, b)).length, 3 ** sheet.length);
  });
  const opening = [1, 1, 0, 0, 1, 0, 0, 0, 1];
  assert.equal(commuting([opening], 3).length, 5);
  assert.equal(commuting(commuting([opening], 3), 3).length, 2);
});

test("two matrices with two rows: commuting twice leads back unless the ring has 27 elements", () => {
  for (const a of all(4))
    for (const b of all(4)) {
      const ring = made([a, b], 2);
      const back = commuting(commuting([a, b], 2), 2);
      assert.equal(ring.length === back.length, ring.length !== 3);
      assert.deepEqual(reduced([...ring, ...back]), reduced(back));
      if (ring.length === 3) {
        // It keeps a line, so in a suitable basis all its matrices are triangular.
        const lines = [[1, 0], [0, 1], [1, 1], [1, 2]].filter(([x, y]) => ring.every((m) => ((m[0] * x + m[1] * y) * y + 3 * 4 - (m[2] * x + m[3] * y) * x) % 3 === 0));
        assert.equal(lines.length, 1);
      }
    }
  const some = made([[1, 0, 0, 0], [0, 1, 0, 0]], 2);
  assert.equal(key(span(some, 2)), key(all(4).filter((m) => m[2] === 0)));
});
