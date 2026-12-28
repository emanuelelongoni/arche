import assert from "node:assert/strict";
import test from "node:test";
import { GROUPS, families, family, third } from "../../components/study/hands/grp-actions/rings.ts";
import { angleSaid, digits, dot, eigen, eigenvector, longest, send, singular, unit, type Map2 } from "../../components/study/hands/lin-svd/plane.ts";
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

test("the reader's own map: a number that is not 0 is never shown as 0, and an angle is said to be 0°, 90° or 180° only where it is", () => {
  const nearlySingular: Map2 = { a: 1.8, b: 1.7, c: 1.7, d: 1.6 };
  assert.deepEqual(eigen(nearlySingular).map(digits), ["3.40", "−0.00294"]);
  assert.deepEqual(singular(nearlySingular).map(digits), ["3.40", "0.00294"]);
  const said = (m: Map2, at: number) => angleSaid(m, send(m, unit(at)), send(m, unit(at + 90)));
  assert.equal(said(nearlySingular, 0), "nearly 0°, but not quite");
  assert.equal(said(nearlySingular, 70), "nearly 180°, but not quite");
  assert.equal(said({ a: 1, b: 1.6, c: 0, d: 1.5 }, 70), "nearly 90°, but not quite");
  // Every map with entries in tenths, taken in larger steps, and always the ones whose determinant is as small as it can be.
  const n = [-18, -17, -13, -10, -8, -5, -1, 0, 1, 2, 3, 7, 9, 10, 13, 16, 17, 18];
  let tried = 0;
  for (const a of n) for (const b of n) for (const c of n) for (const d of n) {
    const det = a * d - b * c;
    if (Math.abs(det) > 3) continue;
    const m = { a: a / 10, b: b / 10, c: c / 10, d: d / 10 };
    const [s1, s2] = singular(m);
    tried++;
    for (const v of [s2, s2 * s2]) assert.equal(Number(digits(v)) === 0, det === 0, JSON.stringify(m));
    for (const e of eigen(m)) if (det) assert.notEqual(Number(digits(e).replace("−", "-")), 0, JSON.stringify(m));
    if (!det && eigen(m).length) assert.equal(Number(digits(eigen(m)[1])), 0, JSON.stringify(m));
    for (const at of [0, 20, 70, 135]) {
      const [x, y] = [send(m, unit(at)), send(m, unit(at + 90))];
      if (Math.hypot(...x) < 1e-9 || Math.hypot(...y) < 1e-9) continue;
      assert.equal(/^(0|180)°$/.test(angleSaid(m, x, y)), det === 0, `${JSON.stringify(m)} ${at} ${angleSaid(m, x, y)}`);
      if (s1) for (const v of [x, y]) assert.notEqual(Number(digits(Math.hypot(...v))), 0);
    }
  }
  assert.ok(tried > 1000);
});
