import assert from "node:assert/strict";
import test from "node:test";
import { GROUPS, families, family, third } from "../../components/study/hands/grp-actions/rings.ts";
import { dot, eigen, eigenvector, longest, send, singular, unit, type Map2 } from "../../components/study/hands/lin-svd/plane.ts";
import { fibres, injective, surjective, upTo, waysAfter, waysBefore } from "../../components/study/hands/set-maps/maps.ts";

test("triples with the product e: each table is a group, turning keeps the product, and the families are counted", () => {
  for (const g of GROUPS) {
    const all = g.names.map((_, i) => i);
    for (const a of all) for (const b of all) for (const c of all) assert.equal(g.times(g.times(a, b), c), g.times(a, g.times(b, c)));
    for (const a of all) {
      assert.deepEqual([g.times(a, 0), g.times(0, a)], [a, a]);
      for (const b of all) for (const [x, y, z] of family(g, a, b)) assert.equal(third(g, x, y), z);
    }
  }
  assert.deepEqual(GROUPS.map((g) => [families(g).three, families(g).one]), [[11, 3], [11, 3], [5, 1]]);
  const [s3] = GROUPS;
  // (1 2 3)(1 2) = (1 3), with the one on the right first.
  assert.equal(s3.names[s3.times(s3.names.indexOf("(1 2 3)"), s3.names.indexOf("(1 2)"))], "(1 3)");
});

const maps = (n: number, m: number): number[][] => (n ? maps(n - 1, m).flatMap((f) => upTo(m).map((y) => [...f, y])) : [[]]);
test("ways to undo a map: the formulas agree with a list of all maps back", () => {
  for (let n = 0; n <= 4; n++)
    for (let m = 1; m <= 4; m++)
      for (const f of maps(n, m)) {
        const back = maps(m, n);
        assert.equal(waysAfter(f, m), back.filter((g) => f.every((y, x) => g[y] === x)).length);
        assert.equal(waysBefore(f, m), back.filter((h) => h.every((x, y) => f[x] === y)).length);
        assert.equal(injective(f, m), new Set(f).size === n);
        assert.equal(surjective(f, m), new Set(f).size === m);
        assert.equal(fibres(f, m).reduce((a, b) => a + b, 0), n);
      }
});

test("maps of the plane: the right place of the cross, the longest image, the eigenvalues", () => {
  const near = (x: number, y: number) => assert.ok(Math.abs(x - y) < 1e-6, `${x} ${y}`);
  const some = [-1.8, -0.7, 0, 0.6, 1];
  for (const a of some) for (const b of some) for (const c of some) for (const d of some) {
    const m: Map2 = { a, b, c, d };
    const [v, w] = [unit(longest(m)), unit(longest(m) + 90)];
    const [s1, s2] = singular(m);
    near(dot(send(m, v), send(m, w)), 0);
    near(Math.hypot(...send(m, v)), s1);
    near(Math.hypot(...send(m, w)), s2);
    for (let t = 0; t < 180; t += 7) assert.ok(Math.hypot(...send(m, unit(t))) <= s1 + 1e-9);
    for (const l of eigen(m)) {
      const e = eigenvector(m, l);
      assert.ok(Math.abs(l) <= s1 + 1e-6);
      if (e) assert.ok(Math.hypot(send(m, e)[0] - l * e[0], send(m, e)[1] - l * e[1]) < 1e-6);
      else near(Math.hypot(b, c, a - d), 0);
    }
  }
});
