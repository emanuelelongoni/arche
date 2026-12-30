import { test as check } from "node:test";
import assert from "node:assert/strict";
import { ABOVE, CURVES, distinct, GROUPS, RAYS, roots } from "../../components/study/hands/ring-over/over.ts";
import { add, firstPower, IDEALS, inside, INTEGER, isConstant, scale, shift, show, smallest, SYSTEMS, TERMS, weights } from "../../components/study/hands/ring-zeros/zeros.ts";

check("the points on a ray lie on the curve", () => {
  for (const r of RAYS) for (let u = -4; u <= 4; u += 0.5) for (let c = -2; c <= 2; c += 0.25)
    for (const y of roots(r.eq(u, c)) ?? []) if (!y.im) assert.ok(Math.abs(r.at(u + c * y.re, y.re)) < 1e-9);
  assert.deepEqual(roots(RAYS[0].eq(0, 0)), []);
  for (let u = -4; u <= 4; u += 0.5) assert.ok(roots(RAYS[0].eq(u, 0.25))!.length >= 1);
  assert.deepEqual(roots(ABOVE[1].eq(2 / 9))!.map((r) => r.re.toFixed(6)).sort(), ["1.500000", "3.000000"]);
  assert.equal(roots(ABOVE[1].eq(0))!.length, 1);
  for (const c of ABOVE) for (const y of [-3, 0.4, 2]) { const [a, b, d] = c.eq(c.x(y)); assert.ok(Math.abs(a * y * y + b * y + d) < 1e-9); }
});

check("the two curves and their fractions", () => {
  for (const t of [-1.5, -0.5, 0.3, 1.2]) {
    const [a, b] = CURVES[0].at(t), [c, d] = CURVES[1].at(t);
    assert.ok(Math.abs(b * b - a ** 3) < 1e-9 && Math.abs(d * d - c * c * (c + 1)) < 1e-9);
    for (const C of CURVES) { const [x, y] = C.at(t); assert.ok(Math.abs(C.slope(t) * x - y) < 1e-9 && Math.abs((C.steep(t) as number) * x * x - y) < 1e-9); }
  }
});

check("the invariants tell orbits apart", () => {
  for (const G of GROUPS) for (let x = -4; x <= 4; x++) for (let y = -4; y <= 4; y++) {
    const orbit = distinct(G.orbit([x, y])).map(String).sort(), same: string[] = [];
    for (let u = -4; u <= 4; u++) for (let v = -4; v <= 4; v++) if (G.values([u, v]).every((n, i) => n === G.values([x, y])[i])) same.push(String([u, v]));
    assert.deepEqual(same.sort(), orbit);
  }
});

check("three systems lead to a constant, and one has a solution", () => {
  const [a, b, c, d] = SYSTEMS.map((s) => s.fs);
  const y2x2 = shift(a[1], 0, 2), s = shift(a[0], 1, 1);
  assert.ok(isConstant(add(add(y2x2, s, -1), a[0], -1)));
  const p = add(shift(b[0], 1, 0), b[1], -1), q = add(shift(p, 1, 0), scale(b[0], 2));
  assert.equal(show(p), "−2x + 3");
  assert.ok(isConstant(add(scale(q, 2), scale(p, 3))));
  assert.equal(c.every((f) => Object.values(f).reduce((m, n) => m + n, 0) === 0), true);
  assert.ok(isConstant(add(add(add(shift(d[0], 1, 0), d[1], -1), d[2], -1), {})));
});

check("the smallest field with a solution", () => {
  const size = (i: number) => [2, 3, 5, 7, 11, 13].map((p) => smallest(INTEGER[i].fs, p));
  assert.deepEqual(size(0), [1, 2, 1, 2, 2, 1]);
  assert.deepEqual(size(1), [0, 0, 1, 1, 1, 1]);
  assert.deepEqual(size(2), [1, 1, 1, 3, 1, 3]);
  assert.deepEqual(size(3), [0, 1, 0, 0, 0, 0]);
  assert.deepEqual(size(4), [0, 0, 0, 0, 0, 0]);
});

check("weights and powers of monomials", () => {
  assert.deepEqual(weights(TERMS[0].terms, 2), [5, 4, 0]);
  assert.deepEqual(weights(TERMS[1].terms, 2), [6, 6, 6, 0]);
  for (const J of IDEALS) for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) if (i + j) assert.equal(firstPower(J.gens, i, j) > 0, J.on(i, j));
  assert.equal(firstPower(IDEALS[0].gens, 1, 1), 2);
  assert.ok(inside(IDEALS[2].gens, 2, 2));
});
