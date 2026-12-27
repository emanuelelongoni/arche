import assert from "node:assert/strict";
import test from "node:test";
import { D4, Q8, S3, V4, residues } from "../../components/study/hands/grp-foundations/groups.ts";
import { drawn, inside, isSubgroup, join, meet, products, tangle, union } from "../../components/study/hands/grp-foundations/lattice.ts";

test("the drawing of the subgroups: lines join what has nothing in between, and joins and meets are the right ones", () => {
  for (const g of [S3, V4, D4, Q8, residues(12), residues(16)]) {
    const d = drawn(g);
    assert.equal(new Set(d.at.map(([x, y]) => `${x.toFixed(4)} ${y}`)).size, d.all.length);
    for (const [i, j] of d.lines) assert.ok(inside(d.all[i], d.all[j]) && d.at[i][1] < d.at[j][1]);
    for (const h of d.all)
      for (const k of d.all) {
        const above = d.all.filter((s) => inside(h, s) && inside(k, s));
        assert.deepEqual(join(g, h, k), above.reduce((a, b) => meet(a, b)));
        assert.ok(isSubgroup(g, meet(h, k)));
        assert.equal(isSubgroup(g, union(h, k)), inside(h, k) || inside(k, h));
        assert.equal(isSubgroup(g, products(g, h, k)), products(g, h, k).length === join(g, h, k).length);
      }
  }
  assert.deepEqual([S3, D4, residues(12)].map((g) => drawn(g).lines.length), [8, 15, 7]);
});

test("no lines cross in the drawing for the square, and what lies below three subgroups stands in the middle", () => {
  for (const g of [S3, V4, D4, Q8, residues(12)]) {
    const d = drawn(g);
    assert.ok(tangle(d.at.map((a) => a[0]), d.at.map((a) => a[1]), d.lines) < 1000, g.name);
  }
  const d = drawn(D4);
  assert.equal(d.at[d.all.findIndex((h) => String(h) === "0,2")][0], 0.5);
});
