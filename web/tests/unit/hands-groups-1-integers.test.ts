import assert from "node:assert/strict";
import test from "node:test";
import { diagram } from "../../components/study/hands/grp-foundations/divisors.ts";
import { A4, D4, Q8, S3, V4, bits, census, gcd, order, pairs, power, residues, size, subgroups, units, upTo, type Group } from "../../components/study/hands/grp-foundations/groups.ts";
import { cell, divisors, factored, isPrime, lcm, pay, phi, pieces, roots, shares } from "../../components/study/hands/grp-foundations/integers.ts";
import { conjugate, inside, isNormal, isSubgroup, normalClosure, samePattern } from "../../components/study/hands/grp-foundations/lattice.ts";
import { powers, times, type Triple } from "../../components/study/hands/grp-foundations/triples.ts";
import { closure } from "../../components/study/hands/grp-order/sets.ts";

const from1 = (n: number) => upTo(n).map((i) => i + 1);
const isGroup = (g: Group) => upTo(size(g)).every((a) => g.times(a, 0) === a && g.times(0, a) === a && upTo(size(g)).some((b) => !g.times(a, b)) && upTo(size(g)).every((b) => upTo(size(g)).every((c) => g.times(g.times(a, b), c) === g.times(a, g.times(b, c)))));

test("divisors, multiples, coins and shares agree with their definitions", () => {
  for (const n of from1(90)) {
    assert.equal(factored(n).reduce((s, [p, k]) => s * p ** k, 1), n);
    assert.equal(isPrime(n), divisors(n).length === 2);
    assert.equal(divisors(n).reduce((s, d) => s + phi(d), 0), n);
    if (n > 1) {
      const all = pieces(n);
      assert.equal(all.reduce((s, p) => s + p.e, 0) % n, 1 % n);
      for (const { q, e } of all) assert.equal(n / gcd(n, e), q);
    }
    for (const m of from1(90)) {
      const s = shares(m, n);
      assert.deepEqual([m % s.m, n % s.n, gcd(s.m, s.n), s.m * s.n], [0, 0, 1, lcm(m, n)]);
      assert.equal(lcm(m, n), from1(m * n).find((k) => k % m === 0 && k % n === 0));
    }
  }
  for (const coins of [[6, 10, 0], [6, 10, 15], [0, 0, 0], [0, 7, 0], [29, 30, 0], [12, 0, 18], [30, 30, 30]] as [number, number, number][]) {
    const t = pay(coins);
    assert.equal(t.reduce((s, x, i) => s + x * coins[i], 0), coins.reduce(gcd));
    coins.forEach((c, i) => c || assert.equal(t[i], 0));
  }
  for (const m of from1(8)) for (const n of from1(8)) {
    const all = upTo(m).flatMap((i) => upTo(n).map((j) => cell(m, n, i, j)));
    assert.equal(all.flat().length, m * n);
    assert.equal(all.filter((c) => c.length).length, lcm(m, n));
  }
});

test("the drawing of the divisors has a place for each, and no two dots touch", () => {
  for (const n of from1(72)) {
    const { all, at, lines } = diagram(n, 340, 330);
    assert.deepEqual(all, divisors(n));
    for (const [a, b] of lines) assert.ok(at.get(a)![1] > at.get(b)![1] + 10, `${n}: ${a} under ${b}`);
    for (const a of all) for (const b of all) if (a < b) assert.ok(Math.hypot(at.get(a)![0] - at.get(b)![0], at.get(a)![1] - at.get(b)![1]) > 34, `${n}: ${a} and ${b}`);
  }
});

test("a polynomial of degree 2 has at most two roots modulo a prime, and otherwise two factors show why there are more", () => {
  for (const n of upTo(23).map((i) => i + 2)) for (const b of upTo(n)) for (const c of upTo(n)) {
    const { all, pair } = roots(n, b, c);
    if (isPrime(n)) assert.ok(all.length <= 2 && !pair);
    if (all.length > 2) assert.ok(pair);
    if (pair) assert.ok((pair.u * pair.v) % n === 0 && pair.u && pair.v && all.includes(pair.r) && all.includes(pair.s));
  }
});

test("the further groups, and the census of a group", () => {
  for (const g of [A4, bits(4), pairs(residues(3), residues(3)), pairs(S3, residues(2))]) assert.ok(isGroup(g), g.name);
  assert.deepEqual([size(A4), upTo(12).filter((a) => order(A4, a) === 3).length, subgroups(A4).length], [12, 8, 10]);
  for (const g of [A4, V4, Q8, S3, D4, ...from1(24).map(residues), ...from1(24).map(units)]) {
    const rows = census(g);
    const cyclic = upTo(size(g)).some((a) => order(g, a) === size(g));
    assert.equal(rows.reduce((s, r) => s + r.these.length, 0), size(g));
    // The theorem on counting, for each of these groups.
    assert.equal(cyclic, rows.every((r) => r.solutions <= r.d), g.name);
    assert.equal(cyclic, rows.every((r) => r.subs.length === 1), g.name);
    for (const r of rows) {
      assert.equal(r.these.length % phi(r.d), 0);
      assert.equal(r.solutions, upTo(size(g)).filter((x) => power(g, x, r.d) === 0).length);
    }
  }
});

test("the triples form a group, and modulo an odd prime q every q-th power is the identity", () => {
  for (const q of [2, 3, 5]) {
    const all = upTo(q ** 3).map((i): Triple => [i % q, Math.floor(i / q) % q, Math.floor(i / q / q)]);
    const bad = all.filter((g) => powers(q, g, q).at(-1)!.some((x) => x));
    assert.equal(bad.length > 0, q === 2);
    if (q < 4) for (const a of all) for (const b of all) for (const c of all) assert.deepEqual(times(q, times(q, a, b), c), times(q, a, times(q, b, c)));
  }
});

test("normal subgroups, their closure, and groups with the same pattern of subgroups", () => {
  for (const g of [S3, D4, Q8, A4]) for (const h of subgroups(g)) {
    const N = normalClosure(g, h);
    assert.ok(isSubgroup(g, N) && isNormal(g, N) && inside(h, N));
    assert.equal(isNormal(g, h), String(N) === String(h));
    for (const k of subgroups(g)) if (isNormal(g, k) && inside(h, k)) assert.ok(inside(N, k));
  }
  assert.equal(S3.names[conjugate(S3, S3.names.indexOf("(1 3)"), S3.names.indexOf("(1 2)"))], "(2 3)");
  const [a, b] = [S3, pairs(residues(3), residues(3))];
  const to = samePattern(a, b)!;
  const [s, t] = [subgroups(a), subgroups(b)];
  s.forEach((x, i) => s.forEach((y, j) => assert.equal(inside(x, y), inside(t[to[i]], t[to[j]]))));
  assert.ok(samePattern(residues(8), residues(27)) && samePattern(residues(12), residues(18)) && samePattern(residues(30), residues(42)));
  assert.equal(samePattern(D4, Q8), null);
  assert.equal(samePattern(residues(8), residues(6)), null);
});
