import assert from "node:assert/strict";
import test from "node:test";
import { avoiding, divisorsOf } from "../../components/study/hands/ring-avoid/divisors.ts";
import { FACTORS, chain, discriminant, lost, meet, primesIn, resultant } from "../../components/study/hands/ring-common/divisor.ts";
import { highest, ratio, split, zerosModulo } from "../../components/study/hands/ring-content/products.ts";
import { at, content, factor, factorsModulo, isPrime, shift, times, zeros } from "../../components/study/hands/ring-factoring/polynomials.ts";
import { below, next, total, zerosOn } from "../../components/study/hands/ring-grid/conics.ts";
import { angle, closes, direction, factorOf, mul, relation, same, type G } from "../../components/study/hands/ring-turns/directions.ts";

const range = (a: number, b: number) => Array.from({ length: b - a + 1 }, (_, i) => a + i);

test("a product is whole exactly if h is a multiple of n over the content", () => {
  assert.deepEqual([ratio(6, 4), ratio(-6, 3), ratio(0, 5)], ["3⁄2", "−2", "0"]);
  for (const f of [[2, 3], [6, 3], [4, 2], [4, 6]])
    for (const n of [1, 2, 6, 12]) for (const a of range(-12, 12)) for (const b of range(-12, 12)) assert.equal(times(f, [a, b]).every((c) => c % (2 * n) === 0), [a, b].every((c) => (c * content(f)) % (2 * n) === 0));
});

test("the framed coefficient is not divisible by a prime number", () => {
  for (const m of [2, 3, 5])
    for (const g of [[4, 3, 2], [1, 5, 6], [6, -3, 3]]) for (const a of range(-4, 4)) for (const b of range(-4, 4)) {
      const h = [a, b, 1 + Math.abs(a)];
      const [k, l] = [highest(g, m), highest(h, m)];
      if (k < 0 || l < 0) assert.ok(times(g, h).every((c) => c % m === 0));
      else assert.ok(times(g, h)[k + l] % m !== 0);
    }
  assert.ok(times([2, 6, 2], [2, 4, 2]).every((c) => c % 4 === 0));
});

test("a polynomial is the product of its prime numbers and irreducible polynomials", () => {
  for (const a of range(1, 4)) for (const b of range(-6, 6)) for (const c of range(-6, 6)) for (const d of [0, 2, 7]) {
    const f = [d, c, b, a];
    const { numbers, polys } = split(f);
    assert.deepEqual([...numbers.map((p) => [p]), ...polys].reduce((x, y) => times(x, y), [1]).map((x) => x + 0), f);
    assert.ok(numbers.every(isPrime) && polys.every((g) => content(g) === 1 && factor(g) === null));
  }
  assert.deepEqual(zerosModulo([1, 0, 1], 5), [2, 3]);
});

test("directions: the exponents give the angle back, and are unique", () => {
  const all = range(-9, 9).flatMap((a) => range(-9, 9).map((b): G => [a, b])).filter(([a, b]) => a || b);
  const near = (x: number, y: number) => Math.min((((x - y) % 360) + 360) % 360, (((y - x) % 360) + 360) % 360) < 1e-6;
  for (const z of all) {
    const d = direction(z);
    assert.ok(near(angle(z), 45 * d.e + [...d.n].reduce((s, [p, k]) => s + k * angle(factorOf(p)), 0)), z.join());
    const c = closes(d);
    assert.equal(c !== null, !z[0] || !z[1] || Math.abs(z[0]) === Math.abs(z[1]));
    if (c) for (let n = 1; n <= c; n++) assert.equal(near(n * angle(z), 0), n === c);
    for (const w of all) assert.equal(same(d, direction(w)), z[0] * w[1] === z[1] * w[0] && z[0] * w[0] + z[1] * w[1] > 0);
  }
});

test("two angles: the turns lead back, and no fewer do", () => {
  const all = range(1, 9).flatMap((a) => range(-4, 9).map((b): G => [a, b]));
  for (const z of all) for (const w of all) {
    const r = relation(direction(z), direction(w));
    const back = (m: number, n: number) => {
      let x: G = [1, 0];
      const [a, b] = [m < 0 ? [z[0], -z[1]] : z, n < 0 ? [w[0], -w[1]] : w] as [G, G];
      for (let i = 0; i < Math.abs(m); i++) x = mul(x, a);
      for (let i = 0; i < Math.abs(n); i++) x = mul(x, b);
      return x[1] === 0 && x[0] > 0;
    };
    // Up to three turns by each the products are exact.
    for (const m of range(0, 3)) for (const n of range(-3, 3)) if ((m || n) && back(m, n)) assert.ok(r, `${z} ${w}`);
    if (r) {
      const t = (r[0] * angle(z) + r[1] * angle(w)) / 360;
      assert.ok(Math.abs(t - Math.round(t)) < 1e-6);
      for (let m = 1; m < r[0]; m++) for (const n of range(-40, 40)) { const u = (m * angle(z) + n * angle(w)) / 360; if (!closes(direction(w))) assert.ok(Math.abs(u - Math.round(u)) > 1e-7, `${z} ${w} ${m} ${n}`); }
    }
  }
  assert.deepEqual(relation(direction([2, 1]), direction([3, 1])), [8, 8]);
  assert.equal(relation(direction([2, 1]), direction([3, 2])), null);
});

test("largest ideals that avoid a set are prime, if the set contains products", () => {
  for (const m of range(2, 96)) for (const s of range(2, 12)) {
    const { free, largest } = avoiding(m, s, "powers");
    assert.ok(largest.every(isPrime));
    // By the definition: no power of s is a multiple of d.
    assert.deepEqual(free, divisorsOf(m).filter((d) => range(0, 7).every((k) => (s ** k) % d !== 0)));
    for (const d of avoiding(m, s, "two").largest) if (!isPrime(d)) { const p = range(2, d).find((x) => d % x === 0)!; assert.ok(s % p === 0 && s % (d / p) === 0 && s % d !== 0 && (s * s) % d === 0); }
  }
  assert.deepEqual(avoiding(12, 2, "two").largest, [3, 4]);
});

test("the divisor of f and its derivative has one copy less, or as many as before", () => {
  for (const p of [0, 2, 3]) for (const a of range(0, 4)) for (const b of range(0, 4)) for (const c of range(0, 3)) {
    const e = [a, b, c];
    const { d, times: t } = lost(e, p);
    assert.deepEqual(t, e.map((k) => (!k ? 0 : p && k % p === 0 ? k : k - 1)), `${p} ${e}`);
    assert.equal(d.length - 1, t.reduce((s, k, i) => s + k * (FACTORS[i].length - 1), 0));
  }
});

test("the resultant is the product of the values at the roots, and names the primes", () => {
  for (const f of [[-1, -1, 0, 1], [2, -3, 0, 1], [1, 1, 0, 1], [3, -5, 5, 1], [0, 0, 0, 1]])
    for (const a of range(-5, 5)) for (const b of range(-5, 5)) {
      const g = [a, b, 1];
      const rho = resultant(f, g);
      if (f[0] !== 2 && f[0]) {
        const v = zeros(f).reduce<G>((s, [x, y]) => mul(s, [x * x - y * y + b * x + a, 2 * x * y + b * y]), [1, 0]);
        assert.ok(Math.abs(v[0] - rho) < 1e-4 * (1 + Math.abs(rho)), `${f} ${g}: ${rho} ${v}`);
      }
      assert.equal(rho === 0, chain(f, g).at(-1)!.length > 1);
      for (const p of [2, 3, 5, 7, 11]) assert.equal(rho % p === 0, meet(f, g, p).d.length > 1);
      if (rho) for (const p of primesIn(rho)) { const { d, zero } = meet(f, g, p); assert.ok(isPrime(p) && d.length > 1); assert.equal(zero === null, factorsModulo(d, p).every((h) => h.length > 2)); if (zero !== null) assert.ok(at(f, zero) % p === 0 && at(g, zero) % p === 0); }
    }
  assert.equal(resultant([-1, -1, 0, 1], [1, 0, 1]), 5);
});

test("the discriminant of X³ + pX + q", () => {
  for (const p of range(-12, 6)) for (const q of range(-20, 20)) {
    const z = zeros([q, p, 0, 1]);
    const d = discriminant(p, q);
    if (d) assert.equal(z.filter(([, y]) => Math.abs(y) < 1e-6).length, d > 0 ? 3 : 1);
    else if (p) { const t = (-3 * q) / (2 * p); assert.deepEqual(shift([q, p, 0, 1], t).slice(0, 2).map((x) => x + 0), [0, 0]); assert.ok(at([q, p, 0, 1], -2 * t) === 0); }
  }
});

test("few zeros on a grid", () => {
  let seed = 5;
  const seen = new Set<string>();
  for (let i = 0; i < 4000; i++) {
    const f = range(0, 5).map(() => below((seed = next(seed)), 5) - 2);
    const s = 1 + below((seed = next(seed)), 10);
    if (total(f) >= 0) assert.ok(zerosOn(f, s).length <= Math.max(0, total(f)) * s);
    seen.add(`${below((seed = next(seed)), 4)} ${below(next(seed), 4)}`);
  }
  assert.equal(seen.size, 16);
  assert.equal(zerosOn([1, 0, -1, -5, 5, 0], 6).length, 12);
});
