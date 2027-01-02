import assert from "node:assert/strict";
import test from "node:test";
import { fate, place, rate, rests } from "../../components/study/hands/ana-rates/lines.ts";
import { FIRST, LAST, announced, people } from "../../components/study/hands/ana-rates/people.ts";
import { area, arrival, lastDay } from "../../components/study/hands/ana-rates/powers.ts";
import { CORNER, FLAT, SPRING, THREAD, course, endless, keepsTime, period, shaped, turn } from "../../components/study/hands/ana-rates/valleys.ts";
import { G, air, arrives, late, together, way } from "../../components/study/hands/phys-force/falls.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("powers: the areas have the limits that are named, and only the power 1 has neither end", () => {
  for (const a of [0.5, 1, 3]) {
    for (const p of [1.5, 2, 3]) near(area(p, a, 1e12), lastDay(p, a), 1e-5);
    for (const p of [0, 0.25, 0.5]) near(area(p, 1e-16, a), arrival(p, a), 1e-5);
    for (const p of [0, 0.5, 0.9, 1, 1.1, 2]) assert.equal(Number.isFinite(lastDay(p, a)) || Number.isFinite(arrival(p, a)), p !== 1);
  }
  near(lastDay(1.1, 1), 10);
  near(arrival(0.5, 1), 2);
});

test("a drawn law: the exact motion agrees with small steps, never turns, and goes where it is said to go", () => {
  const laws = [[0, 1, 0, -1, -2], [1, -1, 2, 0, 0], [-1, 0.5, 0.5, -2, 1], [2, 1, 3, 1, 2], [-1, -2, -1, -3, -1], [0, 0, 1, 0, 0]];
  for (const law of laws)
    for (let a = -0.5; a <= 4.5; a += 0.25) {
      let x = a;
      const h = 0.0005;
      for (let i = 0; i < 6000; i++) {
        const mid = x + (h / 2) * rate(law, x);
        x += h * rate(law, mid);
      }
      near(place(law, a, 3), x, 2e-3);
      const f = fate(law, a);
      const far = place(law, a, 400);
      if (f.kind === "stays") assert.equal(far, a);
      else if (f.kind === "approaches") near(far, f.place, 1e-3);
      else assert.ok(f.up ? far > 50 : far < -50);
      const dir = Math.sign(place(law, a, 0.01) - a);
      for (let t = 0; t < 6; t += 0.1) assert.ok(dir * (place(law, a, t + 0.1) - place(law, a, t)) >= -1e-12);
    }
  assert.deepEqual(rests([1, -1, 0, 0, 2]), [0.5, 2, 3]);
});

test("the last day that somebody announces wanders with what they know", () => {
  near(people(FIRST), 0.595, 1e-9);
  assert.ok(people(LAST) > 7.7);
  assert.equal(announced(1700, 1700), null);
  for (let to = 1710; to <= LAST; to += 10) {
    const a = announced(1700, to);
    if (a) near(a.line(a.lastDay), 0, 1e-9);
  }
  assert.equal(Math.round(announced(1700, 1960)!.lastDay), 2020);
  assert.equal(Math.round(announced(1700, 2020)!.lastDay), 2028);
});

test("valleys: known times of swings, and the two theorems on narrow ones", () => {
  for (const a of [0.1, 1, 2]) near(period(SPRING, a)!, 2 * Math.PI, 1e-5);
  // A quarter turn to each side: 1 / agm(1, cos 45°) = 1.18034 times as long.
  near(period(THREAD, Math.PI / 2)! / (2 * Math.PI), 1.18034, 1e-4);
  // Half as wide: twice as slow without a spring at the bottom, and √2 times as fast in a corner.
  near(period(FLAT, 0.5)! / period(FLAT, 1)!, 2, 1e-4);
  near(period(CORNER, 1)!, 4 * Math.SQRT2, 1e-2);
  near(period(CORNER, 0.25)! / period(CORNER, 1)!, 0.5, 1e-3);
  assert.equal(keepsTime(FLAT, 0.1, 1), null);
  assert.equal(keepsTime(CORNER, 0.1, 1), null);
  const thread = keepsTime(THREAD, 0.01, 2)!;
  assert.ok(thread > 0.38 && thread < 0.42);
  // A lopsided valley with an edge: let go too far out on the low side, the thing does not come back.
  near(turn(SPRING, 1.5)!, -1.5, 1e-6);
  assert.equal(turn({ v: (x) => (x > 0 ? x * x : -Math.expm1(x)), slope: (x) => (x > 0 ? 2 * x : -Math.exp(x)), level: [] }, 2), null);
  near(period(shaped(4, 0.3, 0), 0.01)!, Math.PI, 1e-3);
  // x²/2 − x⁴/4 is level at 1 and −1: there the thing stays, and from just inside it takes long.
  const hills = shaped(1, 0, -0.25);
  assert.ok(course(hills, 1).kind === "stays" && period(hills, 1) === null && period(hills, 1.2) === null);
  assert.ok(period(hills, 0.95)! > 9);
  // x²/2 + x³/3 is level at −1 with the height 1/6, which it also has at 1/2: from there the thing comes nearer to −1 for ever.
  const hill = shaped(1, 1 / 3, 0);
  assert.deepEqual(course(hill, 0.5), { kind: "nears", place: -1 });
  assert.ok(turn(hill, 0.5) === null && turn(hill, 0.45)! > -1);
  near(endless(hill, 1.8)[0], 0.5);
  near(endless(hills, 1.8)[0], 1);
  // Over a low hill, through a second and deep hollow, and back from far away: 0.9 x² + 0.825 x³ + 0.025 x⁴.
  const long = shaped(1.8, 0.825, 0.025);
  near(turn(long, 1)!, -31.87266752, 1e-6);
  near(period(long, 1)!, 5.97419, 1e-3);
  // V' = 0.1 x (x − 1.25) (x − 4): from 1.3 it swings, but in the other hollow and not about 0.
  assert.equal(course(shaped(0.5, -0.175, 0.025), 1.3).kind, "away");
  // V' = 0.2 x (x + 3)²: only from 1 the thing nears −3. From every other place it comes back.
  const step = shaped(1.8, 0.4, 0.05);
  assert.equal(endless(step, 1.8).length, 1);
  near(endless(step, 1.8)[0], 1);
  assert.ok(course(step, 1).kind === "nears" && period(step, 0.99)! > 9 && period(step, 1.02)! > 14);
});

test("falls: the ways and the times belong together, and the race ends as the text says", () => {
  for (const push of ["square", "speed", "none"] as const) for (const n of [1, 4, 9]) for (const h of [0.05, 1, 6, 1000]) near(way(push, 0.2, arrives(push, 0.2, h, n), n), h, 1e-6 * Math.max(1, h));
  const tau = Math.sqrt(0.2 / G);
  near(late("square", 0.2, 4, 12, 6), tau * Math.LN2, 1e-6);
  near(late("square", 0.2, 4, 0.4, 0.2), 0.07, 5e-3);
  near(late("square", 0.2, 4, 2, 1), 0.1, 5e-3);
  assert.ok(late("speed", 0.2, 4, 2, 1) < 0 && late("speed", 0.2, 4, 2, 1) > -0.1);
  near(late("speed", 0.2, 4, 6, 3), -0.65, 0.03);
  near(2 * 3 - together("square", 0.2, 4, 3), 2 * 0.2 * Math.LN2, 2e-3);
  near(air(0.2, 0.2).part, Math.sqrt(1 - Math.exp(-2)), 1e-9);
  assert.ok(1 - air(185, 2).free ** 2 / air(185, 2).t ** 2 < 0.005);
});
