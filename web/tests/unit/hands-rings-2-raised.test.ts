import assert from "node:assert/strict";
import test from "node:test";
import { angle, common, factorisations, largest, line, prime, same } from "../../components/study/hands/ring-circle/points.ts";
import { COLOURS, divide, minimal, total, type String_ } from "../../components/study/hands/ring-factors/colours.ts";
import { combine } from "../../components/study/hands/ring-factors/combine.ts";
import { norm, quotient, times, type Two } from "../../components/study/hands/ring-factors/numbers-root-two.ts";
import { RINGS, nearest } from "../../components/study/hands/ring-near/lattice.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const near = (x: number, y: number) => assert.ok(Math.abs(x - y) < 1e-9, `${x} ${y}`);
/** All lists of n places with a ≤ b ≤ …. */
const lists = (n: number, of: number[]): number[][] => (n ? lists(n - 1, of).flatMap((l) => of.filter((x) => !l.length || x >= l.at(-1)!).map((x) => [...l, x])) : [[]]);

test("four zeros: the product does not depend on how they are joined, and each factor has its two zeros", () => {
  for (const [a, b, c, d] of lists(4, [0, 3, 8, 14, 23]))
    for (const t of [0.1, 1, 2.7, 4]) {
      near(line(a, b, t) * line(c, d, t), line(a, c, t) * line(b, d, t));
      near(line(a, b, t) * line(c, d, t), line(a, d, t) * line(b, c, t));
      near(line(a, b, angle(a)), 0);
      near(line(a, b, angle(b)), 0);
    }
  assert.deepEqual([[0, 6, 12, 18], [0, 0, 8, 14], [0, 0, 8, 8], [0, 0, 0, 8], [5, 5, 5, 5]].map(factorisations), [3, 2, 2, 1, 1]);
});

test("common divisors: the largest lists, against all parts of the common list", () => {
  const all = lists(4, [0, 6, 12, 18]);
  const inside = (a: number[], b: number[]) => common(a, b).length === a.length;
  for (const f of all)
    for (const g of all) {
      const m = common(f, g);
      const parts = upTo(2 ** m.length).map((s) => m.filter((_, i) => (s >> i) & 1)).filter((l) => l.length % 2 === 0);
      const best = parts.filter((l) => parts.every((k) => !inside(l, k) || k.length === l.length));
      const found = largest(f, g);
      assert.ok(best.every((l) => found.some((k) => same(k, l))) && found.every((k) => best.some((l) => same(k, l))));
      assert.equal(found.length === 1, parts.some((l) => parts.every((k) => inside(k, l))));
    }
});

test("cut at a height: what x² + y² = k and x² = k say", () => {
  for (const c of [-1.5, -1, -0.5, 0, 0.25, 1, 1.25]) {
    const k = 1 - c * c;
    // A conic splits over the complex numbers only if its determinant −k is 0, and x² − k over the reals unless k < 0.
    assert.equal(prime(c, "sphere", true), k !== 0);
    assert.equal(prime(c, "sphere", false), true);
    assert.equal(prime(c, "circle", false), k < 0);
    assert.equal(prime(c, "circle", true), false);
  }
});

test("a quotient or its double is near a number of the ring", () => {
  for (const ring of Object.values(RINGS))
    for (let x = -1; x <= 1; x += 0.05)
      for (let s = -0.5; s <= 0.5001; s += 0.025) {
        const y = s * ring.w[1];
        const slow = (u: number, v: number) => Math.min(...upTo(13).flatMap((a) => upTo(9).map((b) => Math.hypot(u - (a - 6) - (b - 4) * ring.w[0], v - (b - 4) * ring.w[1]))));
        const [one, two] = [nearest(ring, x, y), nearest(ring, 2 * x, 2 * y)];
        near(one.far, slow(x, y));
        near(two.far, slow(2 * x, 2 * y));
        assert.ok(one.far < 1 || two.far < 1);
      }
});

test("numbers a + b√2: quotients, norms and units", () => {
  const some: Two[] = upTo(11).flatMap((a) => upTo(11).map((b): Two => [a - 5, b - 5]));
  for (const x of some)
    for (const y of some) {
      assert.ok(norm(times(x, y)) === norm(x) * norm(y));
      const q = quotient(y, x);
      if (q) assert.ok(times(x, q).every((v, i) => v === y[i]));
      if (norm(x) && norm(y)) assert.equal(!!q && !!quotient(x, y), !!q && Math.abs(norm(q)) === 1);
      const p = times(x, y);
      if (norm(x)) assert.ok(quotient(p, x)!.every((v, i) => v === y[i]));
    }
});

test("beads: shortest and longest divisions, against all divisions", () => {
  for (const g of COLOURS) {
    const k = g.names.length;
    const strings = (n: number, at = 0): String_[] => (at === k ? [[]] : upTo(n + 1).flatMap((x) => strings(n - x, at + 1).map((t) => [x, ...t])));
    const parts = strings(6).filter((s) => minimal(g, s));
    // Every string of at most as many beads as colours at most: no minimal one is longer.
    assert.ok(parts.every((s) => s.reduce((a, b) => a + b, 0) <= k));
    const lengths = (s: String_, from = 0): number[] => (s.every((n) => !n) ? [0] : parts.slice(from).flatMap((t, i) => (t.every((n, j) => n <= s[j]) ? lengths(s.map((n, j) => n - t[j]), from + i).map((l) => l + 1) : [])));
    for (const s of strings(6)) {
      const cut = divide(g, s);
      assert.equal(!cut, total(g, s) !== 0);
      if (!cut) continue;
      const all = lengths(s);
      assert.deepEqual([cut.few.length, cut.many.length], [Math.min(...all), Math.max(...all)]);
      if (k === 2) assert.equal(cut.few.length, s[0] + s[1] / 2);
    }
  }
  assert.deepEqual([1, 2, 3].map((g) => divide(COLOURS[g], [[], [0, 3, 3], [0, 4, 0, 4], [0, 2, 2, 2]][g])!).map((c) => [c.few.length, c.many.length]), [[2, 3], [2, 4], [2, 3]]);
});

test("the smallest positive combination", () => {
  for (const p of upTo(31).slice(2))
    for (const a of upTo(41).slice(1)) {
      const { d, x, y } = combine(p, a);
      assert.equal(p * x + a * y, d);
      assert.ok(d > 0 && p % d === 0 && a % d === 0);
    }
});
