import assert from "node:assert/strict";
import test from "node:test";
import { GATES, GROUPS, REASONS, built, common, holds, most, reason, speak, type Fits } from "../../components/study/hands/alg-closure/fits.ts";
import { LAWS, drop, fails, least, pack, unpack, type Table } from "../../components/study/hands/alg-laws/tables.ts";
import { ALGEBRAS, open, read, stage, usual, value } from "../../components/study/hands/alg-laws/words.ts";
import { HOURS, KEYS, fault, gcd, lcm, moved, places, tidy } from "../../components/study/hands/alg-structures/heaps.ts";
import { missing, sides, windows } from "../../components/study/hands/alg-structures/yes-no.ts";

const range = (n: number) => Array.from({ length: n }, (_, i) => i);

test("heaps of hours: for the sum exactly the remainders by a divisor, for the later hour exactly the intervals", () => {
  const all: number[][] = [];
  const grow = (h: number[], most: number) => (h.length === 12 ? all.push(h) : range(Math.min(most + 2, 4)).forEach((k) => grow([...h, k], Math.max(most, k))));
  grow([0], 0);
  assert.ok(all.length > 100000);
  const sums = all.filter((h) => !fault(h, KEYS[0].of)).map((h) => h.join());
  assert.deepEqual(sums.sort(), [1, 2, 3, 4].map((d) => HOURS.map((x) => x % d).join()).sort());
  for (const h of all) assert.equal(!fault(h, KEYS[1].of), HOURS.every((i) => !i || h[i] === h[i - 1] || !h.slice(0, i).includes(h[i])));
});

test("pressing an hour goes through all heaps and a new one", () => {
  let h = HOURS.map((x) => x % 4);
  const seen = range(5).map(() => ((h = moved(h, 5)), h.join()));
  assert.equal(new Set(seen).size, 5);
  assert.equal(seen[4], HOURS.map((x) => x % 4).join());
  assert.deepEqual(tidy([3, 3, 1]), [0, 0, 1]);
});

test("the table of two remainders, and the fourth corner", () => {
  for (const m of [2, 3, 4, 6]) for (const n of [2, 3, 4, 6]) {
    const t = places(m, n);
    assert.equal(t.flat().filter((c) => c.length).length, lcm(m, n));
    assert.ok(t.flat().every((c) => !c.length || c.length === 12 / lcm(m, n)));
    for (const a of HOURS) for (const c of HOURS) {
      const [one, other] = [t[a % m][c % n], t[c % m][a % n]];
      assert.equal(one.length > 0, other.length > 0);
      assert.equal(one.length > 0, (a - c) % gcd(m, n) === 0);
      if (one.length) assert.ok(other.includes((a - one[0] + c + 12) % 12));
    }
  }
});

test("three numbers and their windows", () => {
  assert.deepEqual(sides([12, 18, 40]), { low: [6, 2, 4], high: [36, 360, 120], left: 12, right: 12 });
  for (const a of range(20)) for (const b of range(20)) for (const c of range(20)) {
    const t = [a + 1, b + 1, c + 1];
    const { left, right } = sides(t);
    assert.equal(left, right);
    assert.equal(windows(t).filter((w) => w.seen.filter(Boolean).length > 1).reduce((n, w) => n * w.p, 1), left);
  }
  assert.deepEqual(missing(6, 10), [2, 4, 8, 14]);
  assert.deepEqual(missing(3, 6), []);
  assert.equal(missing(11, 12).at(-1), 109);
});

test("formulas: open places, value, and other algebras", () => {
  const of = (s: string) => s.split(" ");
  assert.deepEqual(open(of("· + 2 3 4")), [1, 2, 3, 2, 1, 0]);
  const t = read(of("+ · 2 − 5 · + 1 1 4"));
  assert.equal(usual(t), "2 · (−5) + (1 + 1) · 4");
  assert.deepEqual(ALGEBRAS.map(({ a }) => value(t, a)), [-2, 10, 4, 5]);
  assert.deepEqual([["ab", "ab"], ["aab", "aba"], ["abb", "ab"], ["ab", "ac"]].map(([u, v]) => stage(u, v)), [0, 1, 2, 3]);
});

test("tables, parcels, and wishes for three switches", () => {
  const game: Table = [[0, 0, 2], [0, 1, 1], [2, 1, 2]];
  assert.deepEqual(LAWS.map((_, k) => !fails(game, k)), [true, true, false, true, false]);
  for (const k of range(200)) assert.equal(pack(...unpack(k)), k);
  assert.equal(pack(1, 1), 4);
  // Every wish that respects the order and is not constant comes from its least positions, and there are 18 of these.
  let can = 0;
  for (const bits of range(256)) {
    const w = range(8).map((u) => !!((bits >> u) & 1));
    if (drop(w)) continue;
    const low = least(w);
    assert.deepEqual(range(8).map((u) => low.some((v) => (u & v) === v)), w);
    if (!w[0] && w[7]) can++;
  }
  assert.equal(can, 18);
});

test("there and back in a table, and what can be built from gates", () => {
  for (const bits of range(4096)) {
    const f: Fits = range(3).map((x) => range(4).map((y) => !!((bits >> (4 * x + y)) & 1)));
    for (const g of [[], [0], [1, 2], [0, 1, 2]]) assert.deepEqual(common(f, speak(f, common(f, g))), common(f, g));
  }
  const rows = (g: number[]) => built(g).length;
  assert.deepEqual([[], [0], [0, 1], [2], [3], [0, 2], [0, 3]].map(rows), [2, 3, 4, 4, 2, 16, 4]);
  const wishes = range(16).map((n) => [8, 4, 2, 1].map((b) => (n & b ? 1 : 0)));
  for (const set of range(16)) {
    const gates = range(4).filter((g) => (set >> g) & 1);
    const can = built(gates).map((a) => a.row.join());
    for (const w of wishes) if (reason(gates, w)) assert.ok(!can.includes(w.join()));
  }
  assert.equal(REASONS.length, 5);
  assert.equal(GATES[3].of(1, 1, 1), 1);
});

test("coffees and laws", () => {
  for (const p of range(8)) for (const e of range(9)) for (const y of range(21)) {
    const can = range(40).filter((k) => e + k * (p + 1) <= y);
    assert.equal(most(p + 1, e, y), can.length ? can.at(-1) : null);
  }
  for (const g of GROUPS) for (const k of range(25)) assert.equal(holds(g, k), g.every((n) => range(n).every((v) => (k * v) % n === 0)));
});
