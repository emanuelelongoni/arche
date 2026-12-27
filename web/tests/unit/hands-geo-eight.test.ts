import assert from "node:assert/strict";
import test from "node:test";
import { PATHS, turned } from "../../components/study/hands/geo-eight/half-plane.ts";
import { overGrid, tent, wave } from "../../components/study/hands/geo-eight/lattice.ts";
import { GOOD, POINTS, mixture, side } from "../../components/study/hands/geo-eight/mixture.ts";
import { RING, byPairs, evenly, share } from "../../components/study/hands/geo-eight/ring-road.ts";

const near = (a: number, b: number, by: number) => assert.ok(Math.abs(a - b) < by, `${a} is not ${b}`);
/** Places on the ring that look random and are the same in every run. */
const places = (n: number, seed: number) => Array.from({ length: n }, (_, i) => (((i + 1) * (seed + 1) * 0.6180339887) % 1) * RING);

test("the overlaps, pair by pair and wave by wave, are one sum, and seven cars never fit", () => {
  for (const n of [5, 6, 7])
    for (let seed = 0; seed < 12; seed++) {
      const at = places(n, seed);
      let waves = 0;
      for (let k = 0; k <= 4000; k++) waves += share(at, k);
      // The waves above K add up to at most 12n²/(π²K).
      near(waves, byPairs(at), (12 * n * n) / (Math.PI ** 2 * 4000));
      near(share(at, 0), (n * n) / 6, 1e-9);
      assert.ok(byPairs(at) >= (n * n) / 6 - 1e-9);
      if (n === 7) assert.ok(byPairs(at) > 8);
    }
  for (const n of [5, 6]) near(byPairs(evenly(n)), n, 1e-9);
  for (let k = 1; k < 30; k++) near(share(evenly(6), k), 0, 1e-9);
});

test("the tent over a grid is its transform over the dual grid, divided by the spacing", () => {
  for (const D of [0.5, 0.85, 1, 1.4, 3]) {
    let other = 1;
    for (let k = 1; k <= 20000; k++) other += 2 * wave(k / D);
    near(overGrid(D), other / D, 1e-4);
    if (D >= 1) assert.equal(overGrid(D), 1);
  }
  assert.equal(tent(1), 0);
});

test("the map z → −1/z sends each of the four paths where the plate says", () => {
  PATHS.forEach((p, i) => {
    assert.equal(PATHS[p.to].to, i);
    assert.ok(p.at(1)[0] === 0 && p.at(1)[1] === 1);
    for (const t of [0.05, 0.3, 0.8, 1]) {
      const [x, y] = turned(p.at(t));
      if (i === 1) assert.ok(Math.abs(x) < 1e-12 && y >= 1 - 1e-12);
      if (i === 3) assert.ok(Math.abs(x) < 1e-12 && y <= 1 + 1e-12);
      // The arcs lie on the circles of the radius 1/√2 about (±1 + i)/2, which pass through 0, ±1 and i.
      if (i === 0 || i === 2) near((x - (i ? -0.5 : 0.5)) ** 2 + (y - 0.5) ** 2, 0.5, 1e-12);
    }
    const [x] = turned(p.at(1e-6));
    if (i === 0) near(x, 1, 1e-5);
    if (i === 2) near(x, -1, 1e-5);
  });
});

test("only one constant keeps the transform from being negative, and the first function has the right sign for all", () => {
  const at = (s: number) => POINTS.findIndex((p) => Math.abs(p - s) < 1e-9);
  for (const s of [2, 4, 6, 8]) for (const c of [0, 1, GOOD, 7]) near(mixture(c, 1)[at(s)], 0, 0.05);
  for (const c of [0, 1, GOOD, 8]) for (const [i, v] of mixture(c, -1).entries()) if (POINTS[i] >= 2) assert.ok(v <= 0.06);
  assert.ok(mixture(GOOD, 1).every((v) => v >= -0.05));
  for (const c of [0, 2, 3]) {
    assert.equal(side(c), "above");
    assert.ok(mixture(c, 1)[at(2.1)] < 0);
  }
  for (const c of [4.5, 6, 8]) {
    assert.equal(side(c), "below");
    assert.ok(mixture(c, 1)[at(1.9)] < 0);
  }
  // At 0 the value is 8640/π.
  near(mixture(GOOD, 1)[0], 8640 / Math.PI, 0.02);
});
