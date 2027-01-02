import assert from "node:assert/strict";
import { test } from "node:test";
import { add, area, by, centroid, circumcentre, dot, factors, falseProof, far, foot, incentre, len, mid, mul, orthocentre, parts, roads, round, shape, sides, sub, tangentChord, thirds, turned, unit, V, W, walked, well, type P, type T } from "../../components/study/hands/geo-triangle/plane.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const SOME: T[] = [];
for (let i = 1; i < 400; i++) {
  const c = [0, 1, 2, 3, 4, 5].map((k) => ((i * (k * k + 7) * 37 + k * 11) % 23) - 11);
  const t: T = [[c[0], c[1]], [c[2], c[3]], [c[4], c[5]]];
  if (Math.abs(area(t)) > 0.4) SOME.push(t);
}

test("the centres are what their names say", () => {
  assert.ok(SOME.length > 100);
  for (const t of SOME) {
    const [o, h, i] = [circumcentre(t), orthocentre(t), incentre(t)];
    near(far(o, t[0]), far(o, t[1]), 1e-6);
    near(far(o, t[0]), far(o, t[2]), 1e-6);
    near(dot(sub(h, t[0]), sub(t[1], t[2])), 0, 1e-5);
    near(dot(sub(h, t[1]), sub(t[2], t[0])), 0, 1e-5);
    const d = sides(t).map((s, k) => (2 * Math.abs(area([i, t[(k + 1) % 3], t[(k + 2) % 3]]))) / s);
    near(d[0], d[1], 1e-6);
    near(d[0], d[2], 1e-6);
  }
});

test("exactly one foot of the false proof is on its side, and the point is on the circumcircle", () => {
  let seen = 0;
  for (const t of SOME) {
    const f = falseProof(t);
    if (!f) continue;
    const [a, b, c] = t;
    near(far(f.K, b), far(f.K, c), 1e-5);
    near(far(a, f.E), far(a, f.F), 1e-5);
    near(far(f.E, b), far(f.F, c), 1e-5);
    const o = circumcentre(t);
    near(far(o, f.K), far(o, a), 1e-4);
    const on = (x: P, end: P) => dot(sub(x, a), sub(end, a)) < dot(sub(end, a), sub(end, a));
    assert.notEqual(on(f.E, b), on(f.F, c));
    seen++;
  }
  assert.ok(seen > 100);
});

test("a triangle is its centroid and its two parts, and their sizes know the sides and the area", () => {
  for (const t of SOME) {
    const { g, Q, P: R } = parts(t);
    const back = [add(g, Q, R), add(g, mul(W, Q), mul(V, R)), add(g, mul(V, Q), mul(W, R))];
    back.forEach((p, i) => near(far(p, t[i]), 0, 1e-9));
    near(sides(t).reduce((s, x) => s + x * x, 0), 9 * (len(Q) ** 2 + len(R) ** 2), 1e-6);
    near(area(t), ((3 * Math.sqrt(3)) / 4) * (len(Q) ** 2 - len(R) ** 2), 1e-6);
    near(far(g, centroid(t)), 0);
  }
});

test("the treasure does not depend on the gallows", () => {
  const dig = (g: P) => mid(turned(g, [-2, 0], 90), turned(g, [2, 0], -90));
  for (const t of SOME) near(far(dig(t[0]), dig([0, 0])), 0);
});

test("no place on a fine net has shorter roads than the well, and the bound is reached exactly if no angle is larger than 120 degrees", () => {
  for (const t of SOME.slice(0, 60)) {
    const w = well(t);
    const least = roads(t, w.at);
    for (let x = -11; x <= 11; x += 0.5) for (let y = -11; y <= 11; y += 0.5) assert.ok(roads(t, [x, y]) >= least - 1e-7);
    const o: T = area(t) > 0 ? t : [t[0], t[2], t[1]];
    const bound = 3 * len(parts(o).Q);
    if (w.corner < 0) near(least, bound, 1e-6);
    else assert.ok(least > bound - 1e-9);
  }
  near(far(well([[1, 0], by(2, W), by(3, V)]).at, [0, 0]), 0);
});

test("the sphere of shapes: the height is the area, and the shadow knows the sides", () => {
  for (const t of SOME) {
    const s = shape(t)!;
    const x = sides(t).map((l) => l * l);
    const sum = x[0] + x[1] + x[2];
    near(dot(s.shadow, s.shadow) + s.height ** 2, 1);
    near(s.height, (4 * Math.sqrt(3) * area(t)) / sum);
    near(x[0] / sum, (1 - s.shadow[0]) / 3);
    near(x[1] / sum, (1 - mul(V, s.shadow)[0]) / 3);
  }
});

test("the third chord comes back exactly at the distance of the two radii", () => {
  for (const [r, d] of [[3, 4], [2, Math.sqrt(32)], [4, 0]]) for (let a = 0; a < 360; a += 17) {
    const p = by(8, unit(a));
    const c: P = [0, -d];
    let q = p;
    for (let i = 0; i < 3; i++) {
      const n = tangentChord(q, c, r);
      near(len(n), 8, 1e-6);
      near(far(c, foot(c, q, n)), r, 1e-6);
      q = n;
    }
    near(far(q, p), 0, 1e-5);
  }
  for (let d = 0; d <= 3; d += 0.25) for (let a = 0; a < 360; a += 17) {
    let q: P = by(8, unit(a));
    for (let i = 0; i < 3; i++) q = tangentChord(q, [0, -d], 5);
    assert.ok(far(q, by(8, unit(a))) > 0.5);
  }
});

test("the walking corner turns the incentre into the excentre opposite to it", () => {
  const { corners, j } = walked(0);
  near(far(incentre(corners), j), 0);
  const m = unit(260);
  near(far(walked(360).j, sub(by(2, m), j)), 0);
  near(far(walked(720).j, j), 0);
});

test("two rounds make a square, three a regular pentagon, in any order", () => {
  for (const z of [[[-3, -2], [1, -2], [3, 2], [-3, 0]], [[-3, -2], [2, -3], [3, 1], [0, 1.5], [-2, 3]]] as P[][]) {
    const n = z.length;
    const ks = Array.from({ length: n - 2 }, (_, i) => i + 2);
    const one = ks.reduce(round, z);
    const two = [...ks].reverse().reduce(round, z);
    one.forEach((p, i) => near(far(p, two[i]), 0, 1e-9));
    factors(one).forEach((c, l) => l > 1 && near(len(c), 0));
    assert.ok(len(factors(one)[1]) > 0.1);
  }
});

test("the thirds of the angles make an equilateral triangle, for both directions", () => {
  for (const t of SOME) {
    const s = sides(thirds(t));
    near(s[0], s[1], 1e-6);
    near(s[0], s[2], 1e-6);
    assert.ok(s[0] > 0);
  }
});
