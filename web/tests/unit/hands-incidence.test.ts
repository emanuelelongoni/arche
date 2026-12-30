import assert from "node:assert/strict";
import { test } from "node:test";
import { arrows, closest, cross, cut, drawing, favourite, hull, lattice, lines, often, products, sums, type P } from "../../components/study/hands/geo-incidence/small.ts";
import { joints, PLANES } from "../../components/study/hands/geo-incidence/space.ts";

let seed = 11;
const next = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
const some = (n: number, r: number): P[] => [...new Map(Array.from({ length: n }, () => [next(r), next(r)] as const).map((p) => [String(p), p])).values()];

test("the closest line to a point beside it has exactly two of the points, and there are enough lines", () => {
  for (let k = 0; k < 1500; k++) {
    const p = some(3 + next(12), 5);
    const best = closest(p);
    if (!best) continue;
    assert.equal(best.line.length, 2);
    assert.ok(lines(p).length >= p.length);
    assert.equal(lines(p).reduce((s, l) => s + (l.length * (l.length - 1)) / 2, 0), (p.length * (p.length - 1)) / 2);
  }
  const nine = [0, 1, 2].flatMap((x) => [0, 1, 2].map((y) => [x, y] as const));
  assert.deepEqual([2, 3].map((n) => lines(nine).filter((l) => l.length === n).length), [12, 8]);
});

test("distances, sums and products are as the readings say", () => {
  assert.deepEqual([1, 25, 65, 85].map((m) => often(m, 20)), [760, 1688, 1744, 1520]);
  assert.deepEqual([50, 65, 85, 100, 125, 325].map((m) => arrows(m).length), [12, 16, 16, 12, 16, 24]);
  assert.equal(favourite(20), 65);
  const steps = Array.from({ length: 10 }, (_, i) => i + 1);
  assert.deepEqual([sums(steps), products(steps)], [19, 42]);
  assert.deepEqual([sums([1, 2, 3, 4, 6, 8, 12, 16, 24, 48]), products([1, 2, 3, 4, 6, 8, 12, 16, 24, 48])], [40, 27]);
});

test("every cut has the promised number of sides, and the area is half the number of triangles", () => {
  for (let k = 0; k < 300; k++) {
    const h = hull(some(5, 6));
    if (h.length < 3) continue;
    const { inside, edge } = lattice(h);
    const [I, B] = [inside.length, edge.length];
    const twice = h.slice(2).reduce((s, _, i) => s + cross(h[0], h[i + 1], h[i + 2]), 0);
    assert.equal(twice, 2 * I + B - 2);
    const all = [...inside, ...edge];
    for (const key of [(a: P, b: P) => Math.hypot(a[0] - b[0], a[1] - b[1]), (a: P, b: P) => Math.sin(9 * a[0] + 5 * b[1] + 3 * b[0])]) assert.equal(cut(all, key).length, 3 * all.length - B - 3);
  }
});

test("each four points in a convex position give one crossing", () => {
  const ring = Array.from({ length: 7 }, (_, i) => [Math.cos(i), Math.sin(i)] as const);
  assert.equal(drawing(ring, [0, 1, 2, 3, 4, 5, 6]).crossings, 35);
});

test("the planes are in general position", () => {
  for (let k = 3; k <= 6; k++) {
    const { lines: l, points } = joints(PLANES.slice(0, k));
    assert.equal(l.length, (k * (k - 1)) / 2);
    assert.equal(points.length, (k * (k - 1) * (k - 2)) / 6);
    for (const p of points) {
      assert.ok(p.every((x) => Math.abs(x) < 12));
      assert.equal(PLANES.slice(0, k).filter(([u, c]) => Math.abs(u[0] * p[0] + u[1] * p[1] + u[2] * p[2] - c) < 1e-6).length, 3);
    }
  }
});
