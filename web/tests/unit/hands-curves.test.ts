import assert from "node:assert/strict";
import { test } from "node:test";
import { bends, bent, changes, direction, driver, ellipse, held, inside, isLevel, lane, radius, road, roller, rolled, summits, WAYS } from "../../components/study/hands/geo-curves/road.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const TAU = 2 * Math.PI;

test("the three drivers: shift 4.81, home after three periods, shift −2.76", () => {
  const end = (a: number, c: number, n: number) => road(driver(a, c), TAU * n, 400 * n).at(-1)!;
  near(end(1, 0, 1)[0], 4.80788, 1e-4);
  near(end(1, 0, 1)[1], 0);
  near(Math.hypot(...end(1, 1 / 3, 3)), 0);
  assert.ok(Math.hypot(...end(1, 1 / 3, 1)) > 1 && Math.hypot(...end(1, 1 / 3, 2)) > 1);
  near(end(1, 1, 1)[0], -2.76492, 1e-4);
  near(end(2.404826, 0, 1)[0], 0, 1e-4);
  assert.ok(end(Math.PI, 0, 1)[0] < -1);
});
test("the difference of the lanes counts the turns", () => {
  const start = { round: [[4, 0], [2, 1], [1, 4], [-2, 2], [-4, 0], [-1, -2], [2, -4]], eight: [[4, 0], [3, 3], [-1, -1], [-4, -2], [-4, 2], [-1, 1], [3, -3]], loop: [[5, 0], [2, 3], [0, 1], [1, -0.5], [1, 0.5], [0, -1], [2, -3]] } as Record<string, [number, number][]>;
  for (const [name, turns] of [["round", 1], ["eight", 0], ["loop", 2]] as const) {
    const x = lane(start[name], 0.1);
    assert.equal(x.turns + 0, turns, name);
    assert.ok(!x.still && !x.sharp, name);
    near(x.other - x.length, TAU * 0.1 * turns, 1e-4);
  }
});
test("a lane is measured well at a tight bend, and a road that stops has no lane", () => {
  const with2 = (k: number, q: [number, number]) => ([[4, 0], [2, 1], [1, 4], [-2, 2], [-4, 0], [-1, -2], [2, -4]] as [number, number][]).map((p, j) => (j === k ? q : p));
  const a = lane(with2(2, [-1, 4]), 0.4), b = lane(with2(1, [2.5, -1]), 0.4);
  assert.equal(a.turns, 1);
  near(a.other, 27.29173, 1e-4);
  near(a.other - a.length, TAU * 0.4, 1e-4);
  assert.equal(b.turns, -1);
  assert.ok(lane([0, 1, 2, 3, 4, 5, 6].map((j) => [j - 3, 0]), 0.4).still);
});
test("a lane that leads backwards is measured and drawn between the places of the grid", () => {
  const START = { trip: [[4, 0], [2, 1], [1, 4], [-2, 2], [-4, 0], [-1, -2], [2, -4]], eight: [[4, 0], [3, 3], [-1, -1], [-4, -2], [-4, 2], [-1, 1], [3, -3]], loop: [[5, 0], [2, 3], [0, 1], [1, -0.5], [1, 0.5], [0, -1], [2, -3]] };
  const moved = (l: number[][], j: number, p: number[]) => l.map((x, k) => (k === j ? p : x)) as [number, number][];
  const a = lane(moved(START.trip, 2, [-2, -4]), 2);
  assert.ok(Math.abs(a.other - 54.28508269) < 1e-6 && a.sharp, String(a.other));
  const b = lane(moved(START.eight, 2, [0, 3]), 0.2);
  assert.ok(b.sharp && b.extra < 0.005);
  const c = lane(moved(START.loop, 1, [1, 1]), 2);
  const gaps = c.line.map((p, j) => { const q = c.line[(j + 1) % c.line.length]; return Math.hypot(p[0] - q[0], p[1] - q[1]); });
  assert.ok(Math.max(...gaps) < 0.25, String(Math.max(...gaps)));
  assert.ok(Math.min(...c.line.map((p) => Math.hypot(p[0] - 1.605, p[1] - 0.565))) < 0.12);
  // a road that is regular, but slower than the calculation can judge
  assert.ok(lane([[4, 1], [2, -0.5], [1, 3], [-2, 2.5], [-4, 0], [-1, 1.5], [2, 0]], 0.4).still);
  // against a plain sum over many places
  for (const l of Object.values(START)) for (const d of [0.4, 1.3, 2]) {
    const x = lane(l as [number, number][], d), y = lane(l as [number, number][], d, 20000);
    assert.ok(Math.abs(x.other - y.other) < 1e-8 && x.turns === y.turns);
    const s = y.line.reduce((t, p, j) => t + Math.hypot(p[0] - y.line.at(j - 1)![0], p[1] - y.line.at(j - 1)![1]), 0);
    assert.ok(Math.abs(s - x.other) < 2e-3, `${d} ${s} ${x.other}`);
  }
});
test("a road from its radii closes without the first wave, and then has at least four vertices", () => {
  const end = bent(radius(1, 0, 0, 0)).at(-1)!;
  near(end[0], Math.PI);
  near(end[1], 0);
  assert.equal(changes(radius(1, 0, 0, 0)), 2);
  for (const b of [0, 0.3, 1]) for (const e of [0, 0.2, 0.9]) if (b + e) {
    near(Math.hypot(...bent(radius(0, b, 1, e)).at(-1)!), 0);
    assert.ok(changes(radius(0, b, 1, e)) >= 4);
  }
});
test("every roller keeps the width 2, and its two points of contact lie above each other", () => {
  for (const s of [roller(0, true), roller(3, true), roller(5, true), roller(3, false), roller(5, false)]) {
    for (let k = 0; k < 90; k++) near(rolled(s, k * 0.07).width, 2, 2e-3);
    near(s.reduce((l, p, k) => l + Math.hypot(p[0] - s.at(k - 1)![0], p[1] - s.at(k - 1)![1]), 0), TAU, 2e-3);
  }
  const h = Array.from({ length: 720 }, (_, k) => rolled(roller(3, true), (k * TAU) / 720).middle / 2);
  near(Math.min(...h), 1 - 1 / Math.sqrt(3), 1e-3);
  near(Math.max(...h), 1 / Math.sqrt(3), 1e-3);
});
test("lanes of the ellipse stop on the star, and the star has the length 14", () => {
  let l = 0;
  for (let k = 0; k < 3600; k++) l += Math.hypot(ellipse(((k + 1) * TAU) / 3600).centre[0] - ellipse((k * TAU) / 3600).centre[0], ellipse(((k + 1) * TAU) / 3600).centre[1] - ellipse((k * TAU) / 3600).centre[1]);
  near(l, 14, 1e-3);
  for (const t of [0.3, 1, 2]) { const { rho, centre } = ellipse(t); near(Math.hypot(inside(t, rho)[0] - centre[0], inside(t, rho)[1] - centre[1]), 0); near(Math.hypot(inside(t + 1e-5, rho)[0] - centre[0], inside(t + 1e-5, rho)[1] - centre[1]), 0, 1e-8); }
});
test("the mean number of summits is the sum of the angles over 360°", () => {
  const K = WAYS.map(([, w]) => bends(w).reduce((s, x) => s + x, 0));
  near(K[0], 390); near(K[1], 1080); near(K[2], 723.689, 1e-3);
  WAYS.forEach(([, w], i) => { let s = 0; for (let k = 0; k < 1000; k++) s += summits(w, direction(k, 1000)).length; near((360 * s) / 1000, K[i], 6); near(360 * held(w, 1000, 1000), K[i], 6); });
  // directions with a level side do not count: the plus sign has three summits in all others
  assert.ok(isLevel(WAYS[1][1], direction(0, 1000)));
  for (const n of [20, 200, 1000]) assert.equal(held(WAYS[1][1], n, 1000), 3);
});
