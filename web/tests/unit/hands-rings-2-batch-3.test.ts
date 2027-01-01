import assert from "node:assert/strict";
import test from "node:test";
import { divisors, gcd, mod, upTo } from "../../components/study/hands/ring-quotient/integers.ts";
import { alike, atPrime, bare, complexValue, dividesNear, doesWork, insist, order, PLACES, tent, through } from "../../components/study/hands/ring-points/points.ts";
import { caught, corrected, equation, fits, inWords, largest, primesIn, repair, series, step } from "../../components/study/hands/ring-spec/spectrum.ts";

const ns = upTo(61).slice(2);

test("values of fractions, orders and conjugates", () => {
  for (const p of PLACES)
    for (let a = -30; a < 31; a++)
      for (let b = 1; b < 31; b++) {
        const v = atPrime(a, b, p);
        const low = b / gcd(a, b);
        assert.equal(v === null, low % p === 0);
        if (v !== null) assert.equal(mod(low * v - a / gcd(a, b), p), 0);
        if (a) assert.equal(v === 0, order(a, p) > order(b, p));
      }
  for (let x = -3; x < 4; x++)
    for (let y = -2; y < 3; y++) {
      const [u, v] = complexValue([5, -4, 1], x, y);
      const [s, t] = complexValue([5, -4, 1], x, -y);
      assert.ok(u === s && v === -t);
      assert.equal(!u && !v, x === 2 && Math.abs(y) === 1);
    }
});

test("equal values, and an inverse that is insisted on, by looking at all elements", () => {
  for (const n of ns)
    for (const s of upTo(n)) {
      const nilpotent = (z: number) => mod(z ** 6, n) === 0 || primesIn(n).every((p) => z % p === 0);
      assert.deepEqual(alike(s, n), upTo(n).filter((y) => nilpotent(Math.abs(s - y))));
      const { left, k, one } = insist(n, s);
      const powers = upTo(8).map((i) => upTo(i).reduce((p) => mod(p * s, n), 1 % n));
      for (const x of upTo(n)) assert.equal(x % left === 0, powers.some((p) => mod(p * x, n) === 0));
      assert.equal(mod(s * one - 1, left), 0);
      assert.equal(mod(s ** k * left, n), 0);
      assert.ok(!k || mod(s ** (k - 1) * left, n));
    }
});

test("tents: a common zero exactly on the bare pieces", () => {
  for (const w of [4, 5, 12])
    for (let a = 0; a < 21; a++)
      for (let b = 0; b < 21; b++)
        for (let c = 0; c < 21; c += 2) {
          const holes = bare([a, b, c], w);
          for (let t = 0; t <= 20; t += 0.5) assert.equal(holes.some(([x, y]) => x <= t && t <= y), [a, b, c].every((m) => tent(m, w, t) === 0));
        }
});

test("which of two integers divides the other near a prime", () => {
  for (let a = 1; a < 40; a++)
    for (let b = 1; b < 40; b++) {
      const r = doesWork(a, b);
      for (let i = 1; i < 41; i++) assert.equal((i * b) % a === 0, i % r === 0);
      for (const p of PLACES) {
        assert.equal(dividesNear(a, b, p), r % p !== 0);
        assert.ok(dividesNear(a, b, p) || dividesNear(b, a, p));
      }
    }
});

test("an equation for three integers", () => {
  for (const f of [[12, 20, 45], [30, 42, 70], [240, 239, 238], [211, 223, 227], [1, 1, 1], [36, 100, 225], [240, 240, 240]]) {
    const { g, c } = equation(f);
    assert.equal(c.reduce((s, v, i) => s + v * f[i], 0), g);
    assert.equal(g, f.reduce(gcd));
  }
  for (let a = 1; a < 241; a += 7) for (let b = 1; b < 241; b += 11) for (const d of [1, 97, 128, 210, 240]) assert.equal(equation([a, b, d]).c.reduce((s, v, i) => s + v * [a, b, d][i], 0), gcd(gcd(a, b), d));
  assert.equal(inWords([-9, 1, 1], [36, 100, 225]), "−9 · 36 + 100 + 225");
  assert.equal(inWords([0, -1, 2], ["a", "b", "c"]), "−b + 2c");
});

test("the largest ideals without a power are the primes without the element", () => {
  for (const n of upTo(91).slice(2))
    for (const a of upTo(n)) {
      assert.deepEqual(largest(n, a), primesIn(n).filter((p) => a % p));
      const powers = upTo(9).map((i) => upTo(i).reduce((p) => mod(p * a, n), 1));
      for (const d of divisors(n)) assert.equal(caught(n, a, d) ?? -1, powers.findIndex((p) => p % d === 0));
    }
});

test("the inverse of 1 + aX stops exactly if a is nilpotent", () => {
  for (const n of ns)
    for (const a of upTo(n)) {
      const { list, stops } = series(a, n);
      assert.equal(stops, primesIn(n).every((p) => a % p === 0));
      if (stops) for (let i = 0; i <= list.length; i++) assert.equal(mod((list[i] ?? 0) + a * (list[i - 1] ?? 0), n), i ? 0 : 1);
    }
});

test("a corrected element is idempotent with the same values, and there is one for each set of points", () => {
  for (const n of ns) {
    for (const a of upTo(n)) {
      const { k, e } = corrected(a, n);
      assert.equal(k === null, primesIn(n).some((p) => a % p > 1));
      if (e !== null) assert.ok(mod(e * e, n) === e && primesIn(n).every((p) => e % p === a % p));
    }
    for (const p of primesIn(n)) assert.equal(step(n, [p]) % p, 1);
  }
});

test("fractions in ℤ/n are glued, and the hasty recipe is right where nothing had to be repaired", () => {
  for (const n of [6, 12, 36, 72])
    for (let a = 0; a < 12; a++)
      for (let b = 0; b < 12; b++) {
        const r = repair(n, a, b);
        assert.deepEqual(upTo(n).filter((s) => fits(s, a, 2, n) && fits(s, b, 3, n)), [r.s]);
        assert.equal(mod(r.b1 * r.g2 - r.b2 * r.g1, n), 0);
        assert.equal(r.c1 * r.g1 + r.c2 * r.g2, 1);
        if (!r.m) assert.equal(r.hasty, r.s);
      }
});

test("a small positive value is not drawn on the axis", () => {
  const heights = (d: string) => d.slice(1).split("L").map((s) => Number(s.split(" ")[1]));
  // The square of a map that rises from 0 to 1/20 over the first half.
  const square = heights(through(upTo(101).map((k) => [60 + 2.4 * k, 340 - 300 * (k / 2000) ** 2])));
  assert.deepEqual(square.flatMap((y, k) => (y === 340 ? [k] : [])), [0]);
  // Tents with tops at 12, 13, 13 and half width 12: only 0 is a common zero.
  const sum = (t: number) => [12, 13, 13].reduce((s, c) => s + tent(c, 12, t) ** 2, 0) / (409 / 144);
  const tents = heights(through(upTo(201).map((k) => [40 + 2.4 * k, 290 - 170 * sum(k / 10)])));
  assert.deepEqual(tents.flatMap((y, k) => (y === 290 ? [k] : [])), [0]);
});
