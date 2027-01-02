import assert from "node:assert/strict";
import test from "node:test";
import { arrows, keptLines, pieces, primes, refined, ways } from "../../components/study/hands/grp-pieces/numbers.ts";
import { GROUPS, isNormal, table } from "../../components/study/hands/grp-pieces/series.ts";

const product = (l: number[]) => l.reduce((a, b) => a * b, 1);
const sorted = (l: number[]) => l.filter((n) => n > 1).sort((a, b) => a - b);

test("every route goes down by normal steps, and its table holds the pieces of both routes", () => {
  for (const { name, routes } of GROUPS) {
    for (const { groups } of routes) for (let i = 1; i < groups.length; i++) assert.ok(isNormal(groups[i], groups[i - 1]), name);
    for (const a of routes)
      for (const b of routes) {
        const { q } = table(a.groups, b.groups);
        const steps = (r: typeof a) => r.groups.slice(1).map((g, i) => r.groups[i].size / g.size);
        assert.deepEqual(q.map(product), steps(a));
        assert.deepEqual(steps(b).map((_, j) => product(q.map((row) => row[j]))), steps(b));
        for (const row of q) assert.equal(row.filter((n) => n > 1).length, 1);
      }
  }
});

test("two refined routes through the whole numbers have the same pieces", () => {
  for (let a = 2; a <= 60; a++)
    for (let b = 2; b <= 60; b++) {
      const { first, second, table: t } = refined(a, b);
      const quotients = (s: number[]) => s.slice(1).map((m, i) => m / s[i]);
      for (const s of [first, second]) {
        assert.ok(quotients(s).every(Number.isInteger));
        assert.deepEqual(sorted(quotients(s)), sorted(t.flat().filter(Number.isFinite)));
      }
    }
});

test("ways through a cyclic group are orders of its prime factors", () => {
  const orders = (l: number[]): string[] => (l.length ? l.flatMap((p, i) => orders(l.filter((_, j) => j !== i)).map((r) => `${p} ${r}`)) : [""]);
  for (let n = 1; n <= 250; n++) assert.equal(ways(n), new Set(orders(primes(n))).size);
  assert.deepEqual([ways(60), ways(1024), ways(210)], [12, 1, 24]);
});

test("the quarter turn keeps two lines, one or none", () => {
  for (const p of [2, 3, 5, 7, 11, 13, 17, 19, 29]) assert.equal(keptLines(p).length, p === 2 ? 1 : p % 4 === 1 ? 2 : 0);
});

test("lists of pieces and of primes", () => {
  assert.deepEqual(pieces("cyclic", 60), { size: 60n, list: ["2", "2", "3", "5"] });
  assert.deepEqual(pieces("all", 4), { size: 24n, list: ["2", "3", "2", "2"] });
  assert.deepEqual(pieces("even", 5), { size: 60n, list: ["A5"] });
  assert.deepEqual(arrows([3, 5, 7]), [[3, 7]]);
});
