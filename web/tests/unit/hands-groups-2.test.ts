import assert from "node:assert/strict";
import test from "node:test";
import { A4, D4, Q8, S3, S4, all, at, clock, conj, doubleCosets, generated, inverse, isNormal, isSubgroup, leftCosets, middle, order, overlap, products, rightCosets, same, size, subgroups, touch, translates, ways } from "../../components/study/hands/grp-cosets/groups.ts";
import { areCosets, blocks, byCosets, clash, mixed, recolour, thrown } from "../../components/study/hands/grp-cosets/blocks.ts";
import { SPLIT, moves } from "../../components/study/hands/grp-cosets/split.ts";

const GROUPS = [S3, S4, A4, D4, Q8, clock(12), clock(6)];

test("cosets: the tables are groups, and products are taken from right to left", () => {
  for (const g of GROUPS) {
    for (const a of all(g)) {
      assert.deepEqual([g.t[a][0], g.t[0][a], g.t[a][inverse(g, a)]], [a, a, 0]);
      for (const b of all(g)) for (const c of all(g)) assert.equal(g.t[g.t[a][b]][c], g.t[a][g.t[b][c]]);
    }
    assert.equal(new Set(g.names).size, size(g));
  }
  assert.equal(S3.names[S3.t[at(S3, "(1 3)")][at(S3, "(1 2)")]].replaceAll("\u00a0", " "), "(1 2 3)");
  // rs = sr⁻¹, and s · sr = r
  assert.equal(D4.names[D4.t[at(D4, "r")][at(D4, "s")]], "sr³");
  assert.equal(D4.names[D4.t[at(D4, "s")][at(D4, "sr")]], "r");
  assert.equal(Q8.names[Q8.t[1][2]], "k");
  assert.deepEqual([S3, D4, Q8, clock(12), A4, S4].map((g) => subgroups(g).length), [6, 10, 6, 6, 10, 30]);
});

test("cosets: two subgroups, the size of their product, how often each element is written, double cosets", () => {
  for (const g of [S3, D4, Q8, clock(12)])
    for (const h of subgroups(g))
      for (const k of subgroups(g)) {
        const hk = products(g, h, k);
        for (const x of hk) assert.equal(ways(g, h, k, x).length, h.filter((y) => k.includes(y)).length);
        assert.equal(same(hk, products(g, k, h)), isSubgroup(g, hk));
        assert.equal(doubleCosets(g, h, k).flat().length, size(g));
        for (const x of all(g)) {
          assert.equal(middle(g, h, x, k).length * overlap(g, h, x, k).length, h.length * k.length);
          for (const y of middle(g, h, x, k)) assert.equal(overlap(g, h, y, k).length, overlap(g, h, x, k).length);
        }
        assert.ok(isSubgroup(g, touch(g, h, k.at(-1)!)));
      }
});

test("cosets: a subset with e is a subgroup exactly when its translates do not overlap, and every element is covered equally often", () => {
  for (const g of [S3, D4, clock(6)])
    for (let bits = 0; bits < 2 ** (size(g) - 1); bits++) {
      const s = all(g).filter((x) => x === 0 || (bits >> (x - 1)) & 1);
      const t = translates(g, s);
      assert.equal(t.reduce((n, p) => n + p.set.length, 0) === size(g), isSubgroup(g, s));
      for (const x of all(g)) assert.equal(t.filter((p) => p.set.includes(x)).length * size(g), t.length * s.length);
    }
});

test("cosets: blocks multiply exactly when they are the cosets of a normal subgroup", () => {
  for (const g of [S3, clock(6), Q8])
    for (const h of subgroups(g)) {
      const c = byCosets(g, h);
      assert.equal(clash(g, c) === null, isNormal(g, h));
      assert.equal(mixed(g, c) === 0, isNormal(g, h));
      assert.equal(thrown(g, h) === null, isNormal(g, h));
      assert.equal(isNormal(g, h), leftCosets(g, h).every((p) => rightCosets(g, h).some((q) => same(p, q))));
    }
  // All cuts of S₃ into at most six blocks.
  const cuts = (n: number): number[][] => (n ? cuts(n - 1).flatMap((c) => [...Array(Math.max(-1, ...c) + 2).keys()].map((b) => [...c, b])) : [[]]);
  assert.equal(cuts(6).length, 203);
  assert.equal(cuts(6).filter((c) => !clash(S3, c)).length, 3);
  for (const c of cuts(6)) if (!clash(S3, c)) assert.ok(areCosets(S3, c));
  // One element goes round through all other blocks and one of its own.
  let c = byCosets(S3, [0, 1]);
  const seen = new Set<string>();
  for (let i = 0; i < 8; i++) seen.add(JSON.stringify(blocks(S3, (c = recolour(S3, c, 1, 6)))));
  assert.equal(seen.size, 4);
});

test("cosets: what permutations do to the three splittings respects products, and the kernel has four elements", () => {
  assert.equal(SPLIT.length, 3);
  const m = S4.lists.map(moves);
  for (const a of all(S4)) for (const b of all(S4)) assert.deepEqual(m[S4.t[a][b]], m[b].map((x) => m[a][x]));
  const v = all(S4).filter((x) => m[x].join() === "0,1,2");
  assert.ok(isNormal(S4, v) && v.length === 4);
  assert.equal(new Set(m.map(String)).size, 6);
  assert.ok(all(S4).every((a) => v.every((x) => v.includes(conj(S4, a, x)))));
  assert.equal(order(S4, at(S4, "(1 2 3 4)")), 4);
  assert.equal(generated(S4, [at(S4, "(1 2 3 4)"), at(S4, "(1 3)")]).length, 8);
});
