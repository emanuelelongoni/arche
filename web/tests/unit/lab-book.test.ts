import assert from "node:assert/strict";
import test from "node:test";
import { GROWTH, INERTIA, NUDGES, PER_TEN, SPIN, STEP, across, energy, exactWait, fit, kinds, letGo, momentum, omega, step, turn, attitude } from "../../lib/lab/book.ts";

const near = (x: number, y: number, by: number) => assert.ok(Math.abs(x - y) <= by, `${x} is not within ${by} of ${y}`);
/** The first times at which the spin about the axis changes its sign, and the largest tilt until `until`. */
function follow(axis: number, nudge: number, until: number) {
  let s = letGo(axis, nudge);
  const crossings: number[] = [];
  let tilt = 0;
  for (let t = 0; t < until; t += STEP) {
    const was = omega(s)[axis];
    s = step(s);
    const w = omega(s);
    if (was * w[axis] < 0) crossings.push(t + (STEP * was) / (was - w[axis]));
    tilt = Math.max(tilt, Math.acos(w[axis] / Math.hypot(...w)));
  }
  return { s, crossings, tilt: (tilt * 180) / Math.PI };
}

test("let go: one turn a second, tilted by the nudge, with the angular momentum upright in the room", () => {
  for (const axis of [0, 1, 2])
    for (const n of [0, ...NUDGES]) {
      const s = letGo(axis, n);
      const w = omega(s);
      near(Math.hypot(...w), SPIN, 1e-12);
      near(w[axis], SPIN * Math.cos((n * Math.PI) / 180), 1e-12);
      const l = turn(attitude(s), s.slice(0, 3)).map((x) => x / momentum(s));
      [0, 1, 0].forEach((x, i) => near(l[i], x, 1e-12));
    }
});

test("about the middle axis the steps give the waits of the exact solution, and keep energy and angular momentum", () => {
  for (const n of NUDGES) {
    const first = letGo(1, n);
    const { s, crossings } = follow(1, n, 14);
    near(crossings[1] - crossings[0], exactWait(n), 1e-5);
    near(energy(s) / energy(first), 1, 1e-10);
    near(momentum(s) / momentum(first), 1, 1e-10);
    const l = turn(attitude(s), s.slice(0, 3)).map((x) => x / momentum(s));
    [0, 1, 0].forEach((x, i) => near(l[i], x, 1e-8));
  }
});

test("about the long and the short axis the book never turns over", () => {
  for (const axis of [0, 2])
    for (const n of NUDGES) {
      const { crossings, tilt } = follow(axis, n, 60);
      assert.equal(crossings.length, 0);
      assert.ok(tilt < 15, `${tilt}`);
    }
});

test("near the middle axis the tilt grows as the linear law says, and each factor of ten costs the same", () => {
  let s = letGo(1, 1e-6);
  const x0 = omega(s)[2];
  for (let i = 0; i < 2 / STEP; i++) s = step(s);
  near(omega(s)[2] / (x0 * Math.cosh(GROWTH * 2)), 1, 1e-6);
  near(GROWTH ** 2, (SPIN ** 2 * (INERTIA[1] - INERTIA[0]) * (INERTIA[2] - INERTIA[1])) / (INERTIA[0] * INERTIA[2]), 1e-9);
  near(exactWait(1e-5) - exactWait(1e-4), PER_TEN, 1e-6);
});

test("the line through the reader's points leaves out what is crossed out", () => {
  const at = (nudge: number, struck?: boolean) => ({ nudge, wait: struck ? 40 : 2 + 1.5 * across(nudge), struck });
  const line = fit([at(3), at(1), at(1, true), at(0.1)])!;
  near(line.at, 2, 1e-9);
  near(line.per, 1.5, 1e-9);
  assert.equal(kinds([at(3), at(1, true), at(0.1)]), 2);
  assert.equal(fit([]), null);
  assert.equal(fit([at(1), at(1)]), null);
});
