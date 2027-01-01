import assert from "node:assert/strict";
import test from "node:test";
import { gcdOf } from "../../components/study/hands/ring-factoring/count.ts";
import * as P from "../../components/study/hands/ring-factoring/polynomials.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const product = (all: P.Poly[], p: number) => all.reduce((a, b) => P.reduce(P.times(a, b), p), [1]);
/** All polynomials of degree n with leading coefficient 1 and the others in the list. */
const monic = (n: number, of: number[]): P.Poly[] => (n ? monic(n - 1, of).flatMap((f) => of.map((c) => [c, ...f])) : [[1]]);

test("factors modulo a prime: their product is right, and none of them splits", () => {
  for (const [p, n] of [[2, 6], [3, 4], [5, 3]])
    for (const f of monic(n, upTo(p))) {
      const all = P.factorsModulo(f, p);
      assert.deepEqual(product(all, p), f);
      for (const g of all) for (let d = 1; 2 * d <= P.degree(g); d++) for (const h of monic(d, upTo(p))) assert.ok(P.remainder(g, h, p).r.length);
    }
});

test("linear equations count the factors, and a solution splits", () => {
  for (const [p, top] of [[2, 7], [3, 5], [5, 3]])
    for (let n = 2; n <= top; n++)
      for (const f of monic(n, upTo(p))) {
        const all = P.factorsModulo(f, p);
        const different = new Set(all.map((g) => g.join())).size === all.length;
        assert.equal(P.degree(P.common(f, P.derivative(f), p)) === 0, different);
        if (!different) continue;
        const b = P.fixed(f, p);
        assert.equal(b.length, all.length);
        const h = b.find((x) => P.degree(x) > 0);
        if (!h) continue;
        const parts = gcdOf(f, h, p);
        assert.ok(parts.length > 1);
        assert.deepEqual(product(parts, p), f);
      }
  assert.equal(P.factorsModulo([0, 2, 0, 0, 0, 1], 3).length, 4);
});

test("cycles have the degrees of the factors of a power minus one", () => {
  for (const [p, top] of [[2, 15], [3, 10], [5, 8]])
    for (let n = 1; n <= top; n++) {
      if (n % p === 0) continue;
      const f = [p - 1, ...Array(n - 1).fill(0), 1];
      assert.deepEqual(P.cycles(n, p).map((c) => c.length).sort((a, b) => a - b), P.factorsModulo(f, p).map(P.degree));
    }
});

test("factors over the integers: every product of two is found, and what is found divides", () => {
  const small = [-2, -1, 0, 1, 3];
  for (const g of [...monic(1, small), ...monic(2, small)])
    for (const h of [...monic(2, small), ...monic(3, [-1, 0, 2])]) {
      const f = P.times(g, h);
      const found = P.factor(f);
      assert.ok(found && P.degree(found) > 0 && P.divide(f, found));
    }
  // No factor is found exactly if there is none with small coefficients: Gauss, and a bound for the zeros.
  for (const f of monic(4, [-2, 0, 1, 2])) {
    const found = P.factor(f);
    const some = [...monic(1, upTo(9).map((x) => x - 4)), ...monic(2, upTo(19).map((x) => x - 9))].some((g) => P.divide(f, g));
    assert.equal(!!found, some, f.join());
  }
  assert.equal(P.factor([2, 1, 0, 1, 1]), null);
  assert.equal(P.factor([1, 0, 0, 0, 1]), null);
  assert.deepEqual(P.factor(P.times([3, 2], [1, 1, 5])), [3, 2]);
});

test("X⁴ + c modulo a prime splits in one of the two cases, and only then", () => {
  for (const p of [2, 3, 5, 7, 11, 13])
    for (const c of upTo(p)) {
      const a = upTo(p).some((s) => (s * s + c) % p === 0);
      const b = upTo(p).some((x) => (4 * x ** 4 - c) % p === 0);
      assert.equal(P.factorsModulo([c, 0, 0, 0, 1], p).length > 1, a || b);
    }
});

test("a power minus a number: the two reasons, against the factors", () => {
  for (let a = -330; a <= 130; a++)
    for (const n of [2, 3, 4, 5]) assert.equal(P.reason(n, a) !== null, a === 0 || P.factor([-a, ...Array(n - 1).fill(0), 1]) !== null, `${n} ${a}`);
  assert.deepEqual([P.reason(12, -4), P.reason(6, -4), P.reason(9, 2), P.reason(6, 8)], [{ four: 1 }, null, null, { q: 3, b: 2 }]);
});

test("the line of the heights: degrees of factors, and nothing below", () => {
  const some = [0, 1, 2, 4, 6, -3];
  for (const f of monic(4, some)) {
    if (!f[0]) continue;
    const { below, whole } = P.edge(f.map((c) => P.height(c, 2)));
    const g = P.factor(f);
    if (below.length) continue;
    if (g) assert.ok(whole.includes(P.degree(g)), f.join());
    if (whole.length === 2) assert.equal(g, null);
  }
});

test("moved sums, zeros and digits", () => {
  const f = [1, 1, 1, 1, 1];
  for (let t = -6; t <= 6; t++) for (let x = -3; x <= 3; x++) assert.ok(P.at(P.shift(f, t), x) === P.at(f, x + t));
  // Every polynomial with the digits of a number: a prime number is irreducible, and its zeros are far from 10.
  for (let r = 11; r < 3000; r++) {
    const digits = [...String(r)].reverse().map(Number);
    if (P.isPrime(r)) assert.ok(P.content(digits) === 1 && P.factor(digits) === null, `${r}`);
    if (r % 7) continue;
    for (const [x, y] of P.zeros(digits)) assert.ok(x <= 1e-6 || Math.hypot(x, y) < 4, `${r}: ${x} ${y}`);
  }
  // Where a polynomial of degree 2 is a product, at most four values are prime.
  for (const g of monic(1, upTo(20).map((x) => x - 10))) for (const h of monic(1, upTo(20).map((x) => x - 10))) assert.ok(upTo(17).filter((m) => P.isPrime(Math.abs(P.at(P.times(g, h), m - 6)))).length <= 4);
});
