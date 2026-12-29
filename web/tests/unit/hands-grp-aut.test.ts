import assert from "node:assert/strict";
import test from "node:test";
import { A4, beads, C5, C6, C8, conjugation, D4, D5, D6, E8, E9, face, innerCount, inverse, inverted, order, Q8, ROUND_CORNER, ROUND_K, S3, subgroups, symmetries, then, type Turn, unit, V4 } from "../../components/study/hands/grp-aut/autos.ts";

const ALL = [C5, C6, C8, V4, E8, E9, S3, D4, D5, D6, Q8, A4];

test("the tables are groups, and what is found respects all products", () => {
  for (const g of ALL) {
    const n = g.names.length;
    assert.equal(new Set(g.names).size, n);
    for (let a = 0; a < n; a++) {
      assert.equal(new Set(g.table[a]).size, n);
      for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) assert.equal(g.table[g.table[a][b]][c], g.table[a][g.table[b][c]]);
    }
    if (n < 10) for (const f of symmetries(g)) for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) assert.equal(f[g.table[a][b]], g.table[f[a]][f[b]]);
    assert.deepEqual(symmetries(g)[0], g.names.map((_, x) => x));
  }
});

test("numbers of symmetries and of conjugations", () => {
  assert.deepEqual([C5, C6, C8, V4, E8, S3, D4, D5, D6, Q8, A4].map((g) => symmetries(g).length), [4, 2, 4, 6, 168, 6, 8, 20, 12, 24, 24]);
  assert.deepEqual([C6, V4, S3, D4, D5, D6, Q8, A4].map(innerCount), [1, 1, 6, 4, 10, 6, 4, 12]);
  const all = new Set(symmetries(D4).map(String));
  D4.names.forEach((_, a) => assert.ok(all.has(String(conjugation(D4, a)))));
});

test("beads, subgroups and inverted elements", () => {
  const sizes = (g: typeof V4) => beads(g).map((p) => p.length);
  assert.deepEqual([V4, C5, C6, S3, E8, Q8, E9].map(sizes), [[1, 3], [1, 4], [1, 1, 2, 2], [1, 2, 3], [1, 7], [1, 1, 6], [1, 8]]);
  assert.deepEqual([D4, V4, Q8, A4].map((g) => subgroups(g).length), [10, 5, 6, 10]);
  const kept = (g: typeof V4) => subgroups(g).filter((s) => symmetries(g).every((f) => s.of.every((x) => s.of.includes(f[x])))).length;
  assert.deepEqual([D4, V4, Q8, A4].map(kept), [4, 2, 3, 3]);
  assert.equal(inverted(D4, symmetries(D4)[0]).filter(Boolean).length, 6);
  for (const g of ALL) for (const f of symmetries(g)) {
    const m = inverted(g, f).filter(Boolean).length;
    assert.ok(m === g.names.length || 4 * m <= 3 * g.names.length);
  }
});

test("the table of the reading has the marks it names", () => {
  assert.equal(order(D4, D4.names.indexOf("r")), 4);
  assert.equal(inverse(Q8, 1), 5);
  assert.equal(unit(A4), 0);
});

test("two turns of the cube give all 24 symmetries of the quaternions", () => {
  const start: Turn = [1, 2, 3];
  const met = new Map([[start.join(), start]]);
  for (const t of met.values()) for (const by of [ROUND_K, ROUND_CORNER]) { const n = then(by, t); if (!met.has(n.join())) met.set(n.join(), n); }
  assert.equal(met.size, 24);
  const at = (a: number) => Q8.names.indexOf(face(a));
  for (const [i, j, k] of met.values()) assert.equal(Q8.table[at(i)][at(j)], at(k));
});
