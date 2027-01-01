import assert from "node:assert/strict";
import test from "node:test";
import { HANDS, airy, beyond, bump, drive, goal, home, late, light, needle, pairs, pass, shadow, soft, string, sums, walk } from "../../components/study/hands/ana-large/near.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} ${b}`);

test("the bright lamp takes the lead with the eighth copy", () => {
  assert.ok(needle(7, 10, 0.99) < 0.5 && needle(8, 10, 0.99) > 0.5);
  close(needle(0, 10, 0.99), 1 / 10.9);
});

test("beyond the edge the average is nearly one unit away", () => {
  // The mean of the normal distribution beyond 2 is 2.3732155.
  close(beyond(2).mean, 2 * 0.3732155, 1e-6);
  assert.ok(Math.abs(beyond(8).mean - 1) < 0.04);
});

test("the sums of Euler's series", () => {
  const s = sums(10, 12);
  close(s[9], 0.0915456, 5e-8), close(s[10], 0.0915819, 5e-8);
  close(goal(10), 0.0915633, 5e-8);
  close(goal(1), 0.5963473623, 1e-9);
});

test("each term is small when it begins", () => {
  close(soft(1), 0), close(soft(2), 1), close(soft(1.5), 0.5);
  for (const lam of [1.5, 7, 50, 3000]) late(lam).forEach((t, k) => k && assert.ok(t.term * t.on <= 2 ** -k * lam ** (1 - k) + 1e-15));
});

test("the pictures of four guests", () => {
  [1, 6, 3].forEach((v, k) => close(pairs(4)[k], v / 10));
  close(pairs(20).reduce((a, b) => a + b), 1);
});

test("the walk of one degree per second and second", () => {
  const a = Math.PI / 180;
  const way = walk((t) => (a * t * t) / 2, () => 1, 0, 360, 200000);
  close(Math.hypot(...way[200000]), 9.375, 0.001);
  close(way.reduce((m, p) => Math.max(m, Math.hypot(...p)), 0), 12.733, 0.001);
  // A smooth walk without a stationary point nearly comes back.
  assert.ok(Math.hypot(...walk((t) => 60 * t, bump, -3, 3, 3000)[3000]) < 1e-4);
});

test("the compass brings a driver away, a growing rate does not", () => {
  const end = drive((t) => (2 + Math.cos(t)) / 3, 5)[600];
  close(end[0], (5 * Math.PI) / 3, 1e-9), close(end[1], 0, 1e-9);
  assert.ok(Math.max(...drive((t) => 1 / Math.sqrt(1 + 0.9 * t), 30).map((p) => Math.hypot(...p))) < 3);
});

test("the average is the same on every circle", () => {
  close(home(20) * 3 ** 20, 377379369, 1e-3);
  for (const r of [0.6, 1, 1.7]) {
    let s = 0;
    for (let i = 0; i < 400; i++) s += pass(r, (2 * Math.PI * i) / 400, 12).real / 400;
    close(s, home(12), 1e-9);
  }
});

test("Airy's function and its formulas", () => {
  close(airy(0), 0.3550280539), close(airy(-1.0187929716), 0.5356566560, 1e-9);
  close(airy(-8), -0.0527050504, 1e-8), close(airy(4), 0.0009515639, 1e-9), close(airy(-2.3381074105), 0, 1e-9);
  assert.ok(Math.abs(light(-5) / airy(-5) - 1) < 0.01 && Math.abs(shadow(4) / airy(4) - 1) < 0.02);
});

test("a slow hand doubles the energy, a blow does not", () => {
  for (const [, hand] of HANDS.slice(0, 2)) for (let p = 0; p < 12; p++) close(string(hand, 12, p).energy, 2, 0.02);
  const blow = Array.from({ length: 24 }, (_, p) => string(HANDS[2][1], 6, (p * Math.PI) / 12).energy);
  close(Math.min(...blow), 1, 0.02), close(Math.max(...blow), 4, 0.03);
  close(string(() => 1, 5, 0.3).way[4000], Math.cos(0.3 + (10 * Math.PI) / 1.5), 1e-9);
});
