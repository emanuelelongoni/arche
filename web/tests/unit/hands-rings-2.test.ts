import assert from "node:assert/strict";
import test from "node:test";
import { combine, divides, euclid, gcd, inverse, lcm, mod, poly, timesFour, upTo, valueAt, valueInFour } from "../../components/study/hands/ring-quotient/integers.ts";
import { elements, exchange, inverseOf, isZero, partner, plus, rootsBelow, same, sumAndProduct, times, type Pair } from "../../components/study/hands/ring-quotient/pairs.ts";
import { PRIMES, coprime, lcmAll, meet, meetAll, nearest, settled, split, stairs, weight } from "../../components/study/hands/ring-crt/remainders.ts";
import { basis, degree, frac, parts, through, valueOf, type Vec3 } from "../../components/study/hands/ring-interpolation/curve.ts";

test("integers: divisors, inverses, and what differences of two numbers reach", () => {
  for (const a of upTo(41))
    for (const b of upTo(41)) {
      const [g, u, v] = euclid(a, b);
      assert.equal(u * a + v * b, g);
      assert.equal(g, gcd(a, b));
      if (a && b) assert.equal(lcm(a, b), upTo(a * b + 1).find((k) => k && k % a === 0 && k % b === 0));
      // Differences of dark numbers: nothing but multiples of g, and g itself.
      const dark = new Set([0, a, b]);
      for (let more = true; more; ) {
        more = false;
        for (const x of [...dark]) for (const y of [...dark]) if (x > y && !dark.has(x - y)) more = !!dark.add(x - y);
      }
      assert.ok(dark.has(g) && [...dark].every((k) => divides(g, k)));
    }
  for (const n of upTo(37).slice(1)) for (const a of upTo(n)) assert.equal(inverse(a, n), upTo(n).find((x) => mod(a * x, n) === mod(1, n)) ?? null);
  assert.equal(combine(2, 6, -1, 10), "2·6 − 1·10");
  assert.equal(poly([-1, 1, 0, 2]), "2X³ + X − 1");
});

test("the four elements form a field, and x² + x is not 0 in it", () => {
  const all = upTo(4);
  for (const x of all) for (const y of all) for (const z of all) {
    assert.equal(timesFour(timesFour(x, y), z), timesFour(x, timesFour(y, z)));
    assert.equal(timesFour(x, y ^ z), timesFour(x, y) ^ timesFour(x, z));
  }
  assert.ok(all.slice(1).every((x) => all.some((y) => timesFour(x, y) === 1)));
  assert.equal(valueInFour([0, 1, 1, 0], 2), 1);
  // A polynomial modulo 2 of degree at most 3 that is 0 at all four elements is 0. So the tool always finds a place.
  for (const c of upTo(16)) {
    const p = upTo(4).map((i) => (c >> i) & 1);
    assert.equal(all.every((x) => valueInFour(p, x) === 0), c === 0);
    assert.equal(valueAt(p, 1, 2), p.reduce((s, k) => s + k, 0) % 2);
  }
});

test("a root is adjoined: inverses, partners, and the exchange of the roots", () => {
  for (const p of [2, 3, 5]) for (const c of upTo(p)) for (const d of upTo(p)) {
    const r = { p, c, d };
    const all = elements(p);
    assert.equal(all.length, p * p);
    assert.deepEqual(times(r, [0, 1], [0, 1]), [mod(-d, p), mod(-c, p)]);
    const field = !rootsBelow(r).length;
    for (const y of all) {
      assert.equal(!!inverseOf(r, y), !partner(r, y));
      if (field) assert.equal(!inverseOf(r, y), isZero(y));
      const z = exchange(r, y);
      assert.ok(same(exchange(r, z), y));
      const [s, n] = sumAndProduct(r, y);
      assert.deepEqual([plus(p, y, z), times(r, y, z)], [[s, 0], [n, 0]]);
      if (field) assert.equal(same(y, z), y[1] === 0);
      for (const w of all) assert.ok(same(exchange(r, times(r, y, w)), times(r, z, exchange(r, w))));
    }
    const roots = rootsBelow(r);
    // One root below is a double one: the factor is a square.
    if (roots.length === 1) assert.deepEqual([mod(-2 * roots[0], p), mod(roots[0] ** 2, p)], [c, d]);
    if (!field) assert.ok(partner(r, [mod(-roots[0], p), 1] as Pair));
  }
});

test("remainders: the pairs that occur, how they are found, and lists of three", () => {
  for (const m of upTo(13).slice(1)) for (const n of upTo(13).slice(1)) {
    let occur = 0;
    for (const r of upTo(m)) for (const s of upTo(n)) {
      const x = upTo(lcm(m, n)).find((k) => k % m === r && k % n === s) ?? null;
      assert.equal(meet(m, n, r, s), x);
      const both = split(m, n, r, s);
      assert.equal(!both, x === null);
      if (x === null) continue;
      occur++;
      assert.ok(both!.i % m === 0 && both!.j % n === 0 && both!.i + both!.j === r - s && mod(r - both!.i, lcm(m, n)) === x);
    }
    assert.equal(occur, lcm(m, n));
  }
  assert.deepEqual(split(8, 12, 3, 7), { i: 8, j: -12 });
  for (const m of [[6, 10, 15], [3, 5, 7], [4, 5, 6], [2, 9, 4], [1, 1, 5]]) {
    const l = lcmAll(m);
    assert.equal(new Set(upTo(2 * l).map((x) => m.map((k) => x % k).join())).size, l);
    m.forEach((_, k) => assert.equal(weight(m, k), upTo(l).find((x) => m.every((n, j) => x % n === (j === k ? 1 % n : 0))) ?? null));
    assert.equal(coprime(m), m.every((_, k) => weight(m, k) !== null));
    for (const x of upTo(l)) assert.equal(meetAll(m, m.map((k) => x % k)), x);
  }
  assert.deepEqual([3, 5, 7].map((_, k) => weight([3, 5, 7], k)), [70, 21, 15]);
});

test("a list of remainders for the first primes, step by step", () => {
  assert.deepEqual(stairs([1, 0, 0, 0, 0, 0]), [1, 3, 15, 105, 1155, 15015]);
  assert.deepEqual(nearest(PRIMES.map((p) => p - 1)), [1, -1, -1, -1, -1, -1]);
  for (const n of [-40, -1, 0, 7, 40, 100]) {
    const x = nearest(PRIMES.map((p) => mod(n, p)));
    assert.equal(x[5], n);
    assert.ok(settled(x) < 4);
  }
});

test("through given points, and a vector taken apart modulo a prime", () => {
  assert.deepEqual(through([{ x: 1, y: 2 }, { x: 2, y: 5 }, { x: 3, y: 4 }]), [frac(-5), frac(9), frac(-2)]);
  for (const s of [[{ x: 0, y: 1 }, { x: 2, y: 2 }, { x: 6, y: 4 }], [{ x: 5, y: -1 }, { x: 0, y: 6 }], [{ x: 3, y: 0 }]]) {
    const p = through(s);
    assert.ok(degree(p) < s.length);
    for (const q of s) assert.ok(Math.abs(valueOf(p, q.x) - q.y) < 1e-9);
    s.forEach((q, i) => s.forEach((o, j) => assert.ok(Math.abs(valueOf(basis(s.map((k) => k.x), i), o.x) - (i === j ? 1 : 0)) < 1e-9, `${q.x}`)));
  }
  for (const p of [2, 3, 5, 7]) for (const a of upTo(p)) for (const b of upTo(p)) for (const c of upTo(p)) {
    const v: Vec3 = [a, b, c];
    const ways = upTo(p).filter((t) => mod(a + b + c - 3 * t, p) === 0);
    const cut = parts(v, p);
    if (cut) assert.deepEqual([ways, cut.rest.map((r) => mod(r + cut.mean, p))], [[cut.mean], v]);
    else assert.equal(ways.length, (a + b + c) % 3 ? 0 : 3);
  }
});
