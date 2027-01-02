import assert from "node:assert/strict";
import test from "node:test";
import { area, plus, slide, type P2 } from "../../components/study/hands/lin-det/areas.ts";
import { excess, round, sweeps, worth } from "../../components/study/hands/lin-det/worth.ts";

const LOW = [-1.5, -1, -0.5, 0, 1, 1.5];
const HEIGHTS = [-3, -2, -1, 0, 1, 2, 3];

test("slides lead every pair of the tool to the box at the height ad − bc", () => {
  const pairs: [P2, P2][] = [[[3, 1], [1, 2]], [[1, 2], [3, 1]], [[-2, 1], [1, 1]], [[0, 2], [-1, 1]]];
  for (const [v0, w0] of pairs) {
    const d = area(v0, w0);
    const v1 = slide(v0, w0, plus(v0, w0, (1 - v0[0]) / w0[0]), 0.13, 5.4, [1, 0]);
    assert.equal(v1[0], 1);
    const w1 = slide(w0, v1, plus(w0, v1, -w0[0]), 0.13, 5.4);
    assert.equal(w1[0], 0);
    assert.ok(Math.abs(w1[1] - d) < 1e-9);
    assert.deepEqual(slide(v1, w1, [1, 0.05], 0.13, 5.4, [1, 0]), [1, 0]);
  }
});

test("the worths of two heights exceed that of the sum by (1 + low) times the smaller height", () => {
  for (const low of LOW)
    for (const h of HEIGHTS)
      for (const k of HEIGHTS) {
        const strip = h * k < 0 ? Math.min(Math.abs(h), Math.abs(k)) : 0;
        assert.ok(Math.abs(excess(h, k, low) - (1 + low) * strip) < 1e-9);
      }
});

test("the sum round a path is the same from every post exactly for the worth −1", () => {
  const paths: P2[][] = [[[1, 1], [4, 2], [2, 5]], [[1, 0], [5, 1], [3, 2], [2, 5]], [[1, 1], [2, 5], [4, 2]], [[1, 1], [5, 5], [5, 1], [1, 5]]];
  const sums = [11, 14, -11, 0];
  paths.forEach((path, i) => {
    for (const low of LOW) {
      const seen = new Set<number>();
      for (let x = -1; x <= 7; x++)
        for (let y = -1; y <= 6; y++) {
          const right = sweeps(path, [x, y]).filter((t) => t < 0).reduce((a, b) => a - b, 0);
          const sum = round(path, [x, y], low);
          assert.ok(Math.abs(sum - (sums[i] + (1 + low) * right)) < 1e-9);
          seen.add(sum);
        }
      assert.equal(seen.size === 1, low === -1);
    }
  });
  assert.equal(worth(-2, 0), 0);
});
