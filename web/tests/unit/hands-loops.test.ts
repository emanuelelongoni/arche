import assert from "node:assert/strict";
import test from "node:test";
import { arc, dot, reach, wild } from "../../components/study/hands/top-loops/ball.ts";
import { band, rim, rounds } from "../../components/study/hands/top-loops/band.ts";
import { north, south } from "../../components/study/hands/top-loops/flat.ts";
import { MAPS, cis, image, nearest, turns, type C } from "../../components/study/hands/top-loops/leash.ts";
import { changes, place } from "../../components/study/hands/top-loops/plan.ts";
import { around, ends, follow, START, STEPS } from "../../components/study/hands/top-loops/roots.ts";
import { NOTES, VOYAGES, short, sums } from "../../components/study/hands/top-loops/voyages.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`);
const last = (v: number, n: number) => sums(v, n)[n];

test("short angles give the true turns if the notes are near enough", () => {
  assert.equal(short(0, 0.5), null);
  near(short(0.9, 1.1)!, 0.2);
  assert.deepEqual(VOYAGES.map((v) => Math.round(v.angle(1) - v.angle(0))), [1, -2, 0, 2]);
  VOYAGES.forEach((v, i) => near(last(i, 48)!, v.angle(1), 1e-9));
  assert.equal(last(1, 4), null);
  near(last(1, 3)!, 1);
  near(last(3, 12)!, 1);
  near(last(3, 24)!, 0);
  for (const n of NOTES.slice(0, -1)) assert.ok(last(3, n) === null || Math.round(last(3, n)!) !== 2, `${n}`);
});

test("the turns of the image change at the roots only", () => {
  assert.deepEqual([0.3, 0.75, 0.8, 0.95, 1.05, 1.15, 1.2, 2].map((r) => turns(image(0, r))), [0, 0, 1, 1, 3, 3, 5, 5]);
  assert.equal(turns(image(0, 1)), null);
  // Between two of the points the image comes nearer to 0 than at the points.
  assert.equal(nearest(0, 1.15).toPrecision(2), "0.0075");
  assert.equal(nearest(0, 0), 1);
  // two places on this circle are nearly equally close, and the nearest of the points lies at the wrong one
  assert.ok(nearest(0, 1.083986) < 0.460203);
  for (let k = 0; k <= 40; k++) for (const m of [0, 1]) {
    const r = k / 20, by = Math.min(...Array.from({ length: 20000 }, (_, j) => Math.hypot(...MAPS[m].at(cis(j / 20000).map((c) => r * c) as [number, number]))));
    assert.ok(nearest(m, r) <= by + 1e-12 && nearest(m, r) > by - 1e-3);
  }
  assert.deepEqual([0.05, 0.95, 1.05, 2].map((r) => turns(image(1, r))), [1, 1, -2, -2]);
  assert.equal(turns(image(1, 1)), null);
});

test("the turns of the wind in the two pictures add up to 2", () => {
  for (const k of [-2, -1, 0, 1, 2]) {
    const t = (f: typeof north) => turns(Array.from({ length: 720 }, (_, j) => f(k, j / 720)) as C[]);
    assert.deepEqual([t(north), t(south)], [1 + k, 1 - k]);
  }
});

test("the timetable goes from one bracket to the other without a jump", () => {
  assert.deepEqual([changes(0), changes(1)], [[0.25, 0.5], [0.5, 0.75]]);
  for (const t of [0, 0.3, 1]) assert.deepEqual([place(0, t), place(1, t).loop, place(1, t).done], [{ loop: 0, done: 0 }, 2, 1]);
  near(place(0.375, 0).done, 0.5);
});

test("the rim closes after one round or after two", () => {
  for (const k of [0, 1, 2, 3]) {
    band(k, 0, 0.3).forEach((c, i) => near(c, band(k, 1, k % 2 ? -0.3 : 0.3)[i]));
    rim(k, 0).forEach((c, i) => near(c, rim(k, rounds(k))[i]));
    if (k % 2) assert.ok(Math.hypot(...rim(k, 0).map((c, i) => c - rim(k, 1)[i])) > 0.5);
  }
});

test("arcs lie on the sphere, and short pieces stay near", () => {
  const [p, q] = [wild(0.1), wild(0.2)];
  near(dot(arc(p, q, 0.4), arc(p, q, 0.4)), 1);
  arc(p, q, 1).forEach((c, i) => near(c, q[i]));
  assert.ok(reach(4) > 1 && reach(64) < 1);
});

test("the roots change places as the reading says", () => {
  assert.deepEqual([ends([0]), ends([1]), ends([2]), ends([3])], [[2, 1, 0], [1, 0, 2], [2, 1, 0], [1, 0, 2]]);
  assert.deepEqual([ends([0, 1, 2, 3])[1], around([0, 1, 2, 3])], [2, [0, 0]]);
  assert.deepEqual([ends([0, 0]), around([0, 0])], [[0, 1, 2], [2, 0]]);
  assert.deepEqual([ends([0, 1, 0]), around([0, 1, 0]), ends([1, 0, 1]), around([1, 0, 1])], [ends([1, 0, 1]), [2, 1], ends([0, 1, 0]), [1, 2]]);
  assert.deepEqual([ends([0, 0, 1, 2, 2, 3]), around([0, 0, 1, 2, 2, 3])], [[0, 1, 2], [0, 0]]);
  assert.ok(follow(0, START)[1].every(([x]) => x > 1) && follow(0, START)[0].length === STEPS + 1);
});
