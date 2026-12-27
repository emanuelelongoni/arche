import assert from "node:assert/strict";
import test from "node:test";
import { clear, pieces as walked, turns, work, type P } from "../../components/study/hands/ana-flux/loops.ts";
import { area, elbow, inside as within, roll, shore } from "../../components/study/hands/ana-flux/planimeters.ts";
import { BORDERS, density, inside, mean, pull } from "../../components/study/hands/ana-flux/shells.ts";
import { asked, bump } from "../../components/study/hands/ana-flux/speeds.ts";
import { border, upright } from "../../components/study/hands/ana-flux/squares.ts";
import { follower, state, states, weights } from "../../components/study/hands/ana-rates/memory.ts";
import { answer, chain, closes, peak, width } from "../../components/study/hands/ana-rates/pushes.ts";
import { circles, pieces, staged, stream } from "../../components/study/hands/phys-force/bodies.ts";
import { hill, reach, summits, time } from "../../components/study/hands/phys-force/hills.ts";
import { LAWS, between, later, type LawName } from "../../components/study/hands/phys-force/planes.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
/** Numbers that look random and are the same each time. */
const dice = (seed: number) => () => (seed = (seed * 16807) % 2147483647) / 2147483647;

test("memory: the state is the average with the weights that are named", () => {
  const roll = dice(7);
  for (const half of [0.25, 1, 3, 16]) {
    const b = Array.from({ length: 6 }, () => 30 * roll());
    const w = weights(6, half);
    near(w.reduce((x, y) => x + y), 1);
    const all = states(b, 12, half);
    near(all[6], [12, ...b].reduce((s, v, i) => s + v * w[i], 0));
    for (let i = 0; i <= 6; i++) near(state(b, 12, half, i), all[i]);
  }
});

test("memory: the delay gives the halving time and the height", () => {
  const { angle, height, half } = follower(76, 365);
  near((angle * 180) / Math.PI, 75, 0.1);
  near(height, 0.259, 0.001);
  near(half, 150, 1);
  // The wave satisfies the law x′ = a(cos ωt − x).
  const [a, w] = [Math.LN2 / half, (2 * Math.PI) / 365];
  for (const t of [0, 40, 200]) near(-w * height * Math.sin(w * t - angle), a * (Math.cos(w * t) - height * Math.cos(w * t - angle)), 1e-12);
});

test("puffs: chains close when they are said to, and stay within their circle", () => {
  for (let h = 50; h <= 150; h++) {
    const n = closes(h);
    if (n === null) {
      assert.equal(h, 100);
      near(width(60, 1), 60);
      continue;
    }
    near(width(n, h / 100), 0, 1e-9);
    for (let k = 1; k < Math.min(n, 60); k++) assert.ok(width(k, h / 100) > 1e-6, `${h} closes after ${k}`);
    const largest = 1 / Math.sin(Math.PI * (Math.abs(h % 100) / 100));
    for (let k = 1; k <= 60; k++) assert.ok(width(k, h / 100) <= Math.abs(largest) + 1e-9);
  }
  near(width(30, 0, 2 ** (-1 / 60)), 25.5, 0.01);
  for (let k = 1; k <= 60; k++) assert.ok(width(k, 1, 0.95) < 20);
  const c = chain(5, 0.13);
  near(c[5][0] - c[4][0], 1);
  near(c[5][1] - c[4][1], 0);
});

test("push: width, delay and peak", () => {
  near(answer(1, 0.05).wide, 10);
  near(answer(1, 0.3).late, 0.25);
  for (const c of [0.05, 0.3, 0.7]) {
    const top = peak(c)!;
    for (let r = 0.01; r < 3; r += 0.01) assert.ok(answer(r, c).wide <= answer(top, c).wide + 1e-12);
  }
  assert.equal(peak(0.75), null);
  for (let r = 0; r < 3; r += 0.1) assert.ok(answer(r + 0.1, 0.75).wide < answer(r, 0.75).wide);
});

test("states: the motions obey their laws, and running back undoes running on", () => {
  for (const law of Object.keys(LAWS) as LawName[])
    for (const s of [[1, 1], [-2, 0.5], [0, -2]] as const) {
      const e = 1e-4;
      const [a, b] = [later(law, [...s], 0.7 - e), later(law, [...s], 0.7 + e)];
      const m = later(law, [...s], 0.7);
      near((b[0] - a[0]) / (2 * e), m[1], 1e-5);
      near((b[1] - a[1]) / (2 * e), LAWS[law].force(m[0]), 1e-5);
      const back = later(law, m, -0.7);
      near(back[0], s[0]);
      near(back[1], s[1]);
    }
});

test("two pictures: one, none or all", () => {
  assert.deepEqual(between(1, -1, 0.5), { kind: "all" });
  assert.deepEqual(between(1, 1, 0.5), { kind: "none" });
  assert.deepEqual(between(1, 1, 1), { kind: "all" });
  assert.deepEqual(between(0, 0, 1.5), { kind: "all" });
  for (const gap of [0.05, 0.25, 0.45, 0.8, 1.3]) {
    const fit = between(1.5, -0.75, gap);
    assert.equal(fit.kind, "one");
    if (fit.kind === "one") near(1.5 * Math.cos(2 * Math.PI * gap) + fit.q * Math.sin(2 * Math.PI * gap), -0.75);
  }
});

test("hills: smooth, and the ends and times are right", () => {
  const h = hill([3.5, 0.75, 1, 2, 1, 0.75, 3.5]);
  for (const [i, v] of [3.5, 0.75, 1, 2, 1, 0.75, 3.5].entries()) near(h.v(i), v);
  for (let x = 0.5; x < 6; x += 0.37) near((h.v(x + 1e-5) - h.v(x - 1e-5)) / 2e-5, h.slope(x), 1e-6);
  const [top] = summits(h);
  near(top, 3);
  assert.deepEqual([reach(h, h.v(top), 1, 1).kind, reach(h, h.v(top), 1, -1).kind], ["summit", "turn"]);
  // A straight slope down to the left of a wall: x″ = −1 from rest over the way 2 takes the time 2.
  const slope = hill([0, 1, 2, 3]);
  const [l, r] = [reach(slope, 2, 1, -1), reach(slope, 2, 1, 1)];
  assert.deepEqual([l.kind, r.kind], ["out", "turn"]);
  near(time(slope, 2, 0, 2), 2, 1e-3);
  // A level place that is no summit, exactly at the line, is never reached. A narrow summit above the line is not jumped over.
  const step = hill([2, 3, 2.25, 2, 1.75, 1, 2]);
  assert.deepEqual([reach(step, 2, 4, -1).kind, reach(step, 2, 4, 1).kind], ["level", "turn"]);
  near(reach(step, 2, 4, -1).at, 3, 1e-3);
  const narrow = hill([0.25, 1, 3.5, 1.25, 1.5, 2.25, 1.75]);
  assert.ok(narrow.v(reach(narrow, 3.5, 3.1, -1).at) > 3.49 && reach(narrow, 3.5, 3.1, -1).kind === "turn");
  // However one draws, there is an answer, and the hill lies below the line in between.
  const roll = dice(11);
  for (let k = 0; k < 150; k++) {
    const g = hill(Array.from({ length: 7 }, () => Math.round(15 * roll()) / 4));
    const [E, x] = [4 * roll(), 0.1 + 5.8 * roll()];
    if (g.v(x) >= E) continue;
    const [a, b] = [reach(g, E, x, -1), reach(g, E, x, 1)];
    assert.ok(a.at <= x && b.at >= x);
    for (const e of [a, b]) if (e.kind === "turn") near(g.v(e.at), E, 1e-6);
    for (let s = a.at + 0.01; s < b.at - 0.01; s += 0.01) assert.ok(g.v(s) < E + 1e-4);
    if (a.kind === "turn" && b.kind === "turn") assert.ok(time(g, E, a.at, b.at) > 0);
  }
});

test("two bodies and a rocket", () => {
  near(circles(4).heavy, 0.2);
  near(circles(1047).heavy * 778e6, 742366, 1);
  near(pieces(0.5, 1), 0.5);
  near(pieces(0.5, 2), 7 / 12);
  near(pieces(0.9, 100000), stream(0.9), 1e-4);
  near(staged(1).gain, Math.log(100 / 12));
  near(staged(2).gain, Math.log(25));
  for (const n of [1, 2, 3, 4, 10]) {
    const { steps, gain } = staged(n);
    near(steps.reduce((s, q) => s + q.full - q.empty, 0), 88);
    near(steps[n - 1].after, 1);
    assert.ok(gain < (8 / 9) * Math.log(100));
  }
});

test("loops: with and against add up to the work that is named", () => {
  const roll = dice(5);
  for (let k = 0; k < 40; k++) {
    const p: P[] = Array.from({ length: 5 }, () => [6 * roll() - 3, 5 * roll() - 2.5]);
    for (const f of ["hill", "even", "turning"] as const) {
      const { along, against } = walked(f, p);
      near(along + against, work(f, p), 1e-9);
    }
    if (clear(p) > 0.3) {
      const { along, against } = walked("hole", p);
      near(along + against, 2 * Math.PI * turns(p), 1e-9);
    }
  }
  assert.equal(turns([[2.5, 0], [-1.5, 2], [-1.5, -2], [2, 2], [-2.5, 0.5], [0.5, -2]]), 2);
  near(clear([[-1, 1], [1, 1], [0, 3]]), 1);
});

test("squares: the border alone tells how many there are", () => {
  const roll = dice(3);
  for (let k = 0; k < 60; k++) {
    const s = { wide: 7, high: 5, on: Array.from({ length: 35 }, () => roll() < 0.5) };
    const n = s.on.filter(Boolean).length;
    const { sides, twice } = border(s);
    assert.equal(4 * n, sides.length + 2 * twice);
    assert.equal(upright(s).work, n);
  }
});

test("planimeter: the wheel tells the area, wherever the pole stands", () => {
  const line = shore([11.5, 7], [3.2, 2.8, 1.2, 3, 3.2, 2.6], 200);
  const size = area(line);
  for (const pole of [[4.5, 1.5], [2, 9], [16, 1]] as P[]) {
    const r = roll(pole, line, 7, 8, 4)!;
    assert.equal(within(pole, line), false);
    near(8 * r.way[line.length], size, 0.01);
  }
  const middle: P = [11.5, 7];
  const round = roll(middle, shore(middle, Array(6).fill(3), 200), 7, 8, 4);
  assert.equal(round?.round, 1);
  near(8 * round!.way.at(-1)! + Math.PI * (49 + 64 - 64), area(shore(middle, Array(6).fill(3), 200)), 0.05);
  const j = elbow([0, 0], [9, 0], 7, 8)!;
  near(Math.hypot(...j), 7);
  near(Math.hypot(j[0] - 9, j[1]), 8);
  assert.equal(elbow([0, 0], [15, 0], 7, 8), null);
});

test("shells: the Earth, the hollow ball, and where the pull grows", () => {
  const earth = [12.4, 10.8, 4.8, 3.6];
  near(pull(earth, 1), 9.82, 0.1);
  near(pull(earth, 1.5), pull(earth, 1) / 2.25);
  for (const r of [0, 0.1, 0.5]) near(pull([0, 0, 8, 8], r), 0);
  near(pull([5.6, 5.6, 5.6, 5.6], 0.5) * 2, pull([5.6, 5.6, 5.6, 5.6], 1));
  near(inside([1, 1, 1, 1], 1), 1);
  const roll = dice(9);
  for (let k = 0; k < 200; k++) {
    const rho = earth.map(() => 16 * roll());
    const r = 0.02 + 0.97 * roll();
    if (BORDERS.some((b) => Math.abs(b - r) < 1e-3)) continue;
    const grows = pull(rho, r - 1e-6) > pull(rho, r);
    const gap = density(rho, r) - (2 / 3) * mean(rho, r);
    if (Math.abs(gap) > 1e-3) assert.equal(grows, gap < 0);
  }
});

test("speeds: the two laws agree only at c", () => {
  for (const v of [0.4, 0.95, 1.05, 2]) assert.ok(Math.abs(asked(v).third - asked(v).fourth) > 0.05);
  assert.equal(asked(1).third, asked(1).fourth);
  assert.equal(bump(1.2), 0);
  assert.equal(bump(0), 1);
});
