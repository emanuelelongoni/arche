import { test } from "node:test";
import assert from "node:assert/strict";
import { fixed, forbids, mod, numerator, power, quadric, root, select, shared, sides, span, sumOf, values, whole } from "../../components/study/hands/nt-remainders/classes.ts";

test("powers, and which moduli forbid an equation", () => {
  for (const m of span(30, 1)) for (const x of span(m)) for (const n of span(7)) assert.equal(power(x, n, m), Number(BigInt(x) ** BigInt(n) % BigInt(m)));
  const e = { a: 5, b: 2, c: 4 };
  assert.deepEqual(span(59, 2).filter((m) => forbids(e, m)), [11, 22, 33, 44, 55]);
  for (const m of span(20, 2)) for (const [k, y] of sides(e, m).left) assert.equal(power(y, 5, m), k);
  assert.deepEqual(whole({ a: 3, b: 2, c: 2 })!.map(Math.abs), [5, 3]);
  assert.deepEqual(whole({ a: 3, b: 1, c: -30 }), [3, -3]);
  assert.equal(whole(e), null);
});

test("two fractions have a root exactly if no prime divides both denominators and the modulus", () => {
  assert.equal(root(2, 3, 100)!.x, 63);
  for (const a of span(11, 2))
    for (const b of span(11, 2))
      for (const m of span(100, 1)) {
        const r = root(a, b, m);
        assert.equal(!!r, shared(a, b, m) === 1);
        assert.equal(!!r, span(m).some((x) => mod((a * x - 1) * (b * x - 1), m) === 0));
        for (const { q, r: v, den } of r?.parts ?? []) assert.equal(mod(den * v, q), 1 % q);
      }
});

test("the largest modulus that gives every number back", () => {
  const gcd = (a: bigint, b: bigint): bigint => (b ? gcd(b, a % b) : a);
  for (const n of span(60, 2)) assert.equal(BigInt(fixed(n).product), span(70, 2).reduce((g, a) => gcd(BigInt(a) ** BigInt(n) - BigInt(a), g), BigInt(0)));
});

test("sums of powers tell a shuffle", () => {
  for (const p of [5, 7])
    for (const i of span(p ** 4)) {
      const v = values([i % p, Math.floor(i / p) % p, Math.floor(i / p ** 2) % p, Math.floor(i / p ** 3)], p);
      const told = span(p - 1, 1).every((k) => sumOf(v, k, p) === (k === p - 1 ? p - 1 : 0));
      assert.equal(told, new Set(v).size === p);
    }
});

test("the factors p in a sum of reciprocal powers", () => {
  assert.equal(numerator(11, 1).whole, BigInt(7381));
  for (const p of [3, 5, 7, 11, 13])
    for (const k of span(27, 1)) {
      const { count } = numerator(p, k);
      if (k % 2) assert.equal(count >= 2, (k + 1) % (p - 1) !== 0 || k % p === 0);
      else assert.equal(count > 0, k % (p - 1) !== 0);
      if (k % 2) assert.ok(count >= 1);
    }
});

test("zeros modulo 7 and whole averages", () => {
  const count = (c: number[]) => span(343).filter((i) => !quadric(c, i % 7, Math.floor(i / 7) % 7, Math.floor(i / 49), 7)).length;
  assert.equal(count([1, 1, 1, 1, 0, 0, 3, 0, 0, 5]), 42);
  assert.equal(count([1, 0, 0, 0, 0, 0, 0, 0, 0, 4]), 0);
  for (const p of [2, 3, 5])
    for (let i = 0; i < Math.min(p ** (2 * p - 1), 60000); i++) {
      const v = span(2 * p - 1).map((j) => Math.floor((i * (p === 5 ? 32 : 1)) / p ** j) % p);
      const s = select(v, p);
      assert.equal(new Set(s).size, p);
      assert.equal(s.reduce((t, j) => t + v[j], 0) % p, 0);
    }
});
