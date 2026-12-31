import assert from "node:assert/strict";
import test from "node:test";
import { GOLDEN, LAST, MEAN, SELF, apart, crowded, dot, nearest, pairs, row, score, seen, spiral, total, touch, twelve, unseen } from "../../components/study/hands/geo-packing/sphere.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} and ${b}`);

test("twelve balls roll from the pile of oranges, and never overlap", () => {
  for (let i = 0; i <= 50; i++) {
    const t = 1 + (i / 50) * (LAST - 1);
    const p = twelve(t);
    assert.equal(pairs(p), 0);
    near(nearest(p).c, Math.max(t / (1 + t * t), (t * t - 1) / (1 + t * t)));
    const touching = p.map((a, j) => p.filter((b, k) => j !== k && touch(a, b)).length);
    assert.deepEqual(touching, Array(12).fill(i === 0 ? 4 : i === 50 ? 1 : 0));
  }
  near(nearest(twelve(GOLDEN)).c, 1 / Math.sqrt(5));
});

test("the polynomial is the one of the proof", () => {
  const P = [(_: number) => 1, (t: number) => t];
  for (let k = 1; k < 9; k++) P.push((t) => ((2 * k + 1) * t * P[k](t) - k * P[k - 1](t)) / (k + 1));
  for (let i = -20; i <= 20; i++) {
    const t = i / 20;
    near(score(t), 105 + 186 * P[1](t) + 368 * P[2](t) + 182 * P[3](t) + 209 * P[4](t) + 45 * P[9](t), 1e-7);
  }
  near(score(1), SELF);
  for (let t = -Math.SQRT1_2; t <= 0.5; t += 1e-3) assert.ok(score(t) < 0);
});

test("the rows: below 13 · 105 without overlap, on average at least 105 N, and equal to that for the icosahedron", () => {
  for (const t of [1, 1.2, GOLDEN, LAST]) twelve(t).forEach((_, i, p) => assert.ok(row(p, i).all < 13 * MEAN && row(p, i).count <= 3));
  twelve(GOLDEN).forEach((_, i, p) => near(row(p, i).all, 12 * MEAN, 1e-6));
  for (const p of [spiral(13), apart(spiral(13)), spiral(5), twelve(1.4)]) assert.ok(total(p) >= MEAN * p.length ** 2 - 1e-6);
});

test("thirteen are pushed apart, and it is not enough", () => {
  const before = spiral(13);
  const after = apart(before);
  assert.ok(nearest(after).angle > 57 && nearest(after).angle < 60);
  assert.ok(crowded(after).some(Boolean));
  const same = Array.from({ length: 13 }, () => before[0]);
  assert.ok(apart(same).every((p) => p.every(Number.isFinite)));
});

test("what is seen is turned back", () => {
  for (const view of [{ yaw: 20, tilt: 20 }, { yaw: 300, tilt: -90 }])
    for (const p of spiral(7)) near(dot(unseen(seen(p, view), view), p), 1);
});
