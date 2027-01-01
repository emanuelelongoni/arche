import assert from "node:assert/strict";
import { test } from "node:test";
import { A, at, B, box, chain, dist, FAR, kept, line, marks, mixed, part, path, pieces, section, sixth, type P } from "../../components/study/hands/geo-conics/table.ts";

const near = (x: number, y: number, e = 1e-6) => assert.ok(Math.abs(x - y) < e, `${x} is not ${y}`);

test("the plane of the reading cuts an ellipse with the half axes 4 and 3, between balls of radius 1 and 9", () => {
  const tilt = (Math.acos(5 / (4 * Math.SQRT2)) * 180) / Math.PI;
  const s = section(tilt);
  assert.equal(s.kind, "ellipse");
  near(s.a, 4);
  near(s.b, 3);
  near(s.balls[0] * Math.SQRT1_2, 1);
  near(s.balls[1] * Math.SQRT1_2, 9);
  near(s.b ** 2 / s.a, FAR);
  assert.deepEqual([0, 30, 45, 60].map((t) => section(t).kind), ["circle", "ellipse", "parabola", "hyperbola"]);
});

test("the ball keeps its number, and a path from any point of the edge with four bounces has the length 20", () => {
  for (const t of [-3.7, -1, 0.4, 2, 3, 4]) {
    const p = path([0, 3], [t, 0], 60);
    const k = (9 * (t * t - 7)) / (9 + t * t);
    p.slice(1).forEach((q, i) => near(kept(p[i], q), k, 1e-5));
  }
  for (let d = 0; d < 360; d += 7) {
    const { path: p, corners } = box((d * Math.PI) / 180);
    near(p.reduce((s, q, i) => s + dist(q, p[(i + 1) % 4]), 0), 20);
    p.forEach((q) => near(q[0] ** 2 / A ** 2 + q[1] ** 2 / B ** 2, 1));
    corners.forEach((c) => near(Math.hypot(...c), 5));
    near(kept(p[0], p[1]), 81 / 25);
  }
});

test("the pieces of a hyperbola end at the edge of the picture", () => {
  for (const p of [[0.5, 0.5], [1, 2], [-0.5, 3.5]] as P[]) {
    assert.ok(Math.abs(mixed(p)!) > 1 / 6);
    // The first piece begins at (4, 0) and the last one ends there. This is the seam and no end of the curve.
    const ends = pieces(mixed(p)!, 8, 7).flatMap((c) => [c[0], c[c.length - 1]]).filter(([x, y]) => Math.hypot(x - 4, y) > 1e-6);
    assert.equal(ends.length, 4);
    for (const [x, y] of ends) assert.ok(Math.abs(Math.abs(x) - 8) < 1e-3 || Math.abs(Math.abs(y) - 7) < 1e-3, `${x}, ${y}`);
  }
});

test("the fifth nail gives an ellipse at (3, 1) and a hyperbola at (1, 2)", () => {
  near(mixed([3, 1])!, 47 / 432);
  near(mixed([1, 2])!, 71 / 288);
  assert.equal(mixed([2, 0]), null);
  const on = pieces(47 / 432, 9, 9).flat();
  on.forEach(([x, y]) => near(x ** 2 / 16 + y ** 2 / 9 + (47 / 432) * x * y, 1));
});

test("the ruler finds points of the ellipse", () => {
  const five = [20, 195, 70, 300, 120].map((d) => at((d * Math.PI) / 180));
  for (let d = 150; d < 331; d += 2) {
    const q: P = [five[0][0] + Math.cos((d * Math.PI) / 180), five[0][1] + Math.sin((d * Math.PI) / 180)];
    const s = sixth(five, line(five[0], q));
    if (s) near(s.six[0] ** 2 / 16 + s.six[1] ** 2 / 9, 1, 1e-4);
  }
});

test("chains close after three, four and six steps from everywhere, and the marks measure the steps", () => {
  const six = Math.sqrt((25 + 2 * Math.sqrt(193)) / 3);
  for (const [R, n] of [[7, 3], [5, 4], [six, 6]]) {
    near(part(R), 1 / n, 1e-5);
    for (const t of [0, 0.4, 1.9, 4]) near(chain(t, R, n)[n], t + 2 * Math.PI);
  }
  assert.ok([5.5, 6, 6.5, 7.5].every((R) => Math.abs(chain(0.3, R, 3)[3] - 0.3 - 2 * Math.PI) > 0.05));
  const m = marks(0.7, 7, 24);
  const c = chain(0.7, 7, 2);
  near(m[8], c[1], 1e-3);
  near(m[16], c[2], 1e-3);
});
