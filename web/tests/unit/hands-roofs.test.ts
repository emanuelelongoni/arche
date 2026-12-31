import assert from "node:assert/strict";
import test from "node:test";
import { climb, columns, dimension, heights, squares, top } from "../../components/study/hands/ana-fractals/ridge.ts";

const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);
const s = (u: number) => Math.abs(u - Math.round(u));
const f = (r: number, x: number) => Array.from({ length: 40 }, (_, n) => r ** n * s(2 ** n * x)).reduce((a, b) => a + b, 0);

test("the heights by halving are the sum of the roofs", () => {
  for (const r of [0.3, 0.5, 0.7]) heights(r, 9).forEach((v, i) => near(v, f(r, i / 512)));
});

test("up and down: the numbers of the ridge, the average over all signs, and the bounds", () => {
  [0, 1, 1, 1.5, 1.5, 1.875, 1.875, 2.1875].forEach((v, m) => near(climb(0.5, m), v));
  for (const r of [0.3, 0.44, 0.5, 0.63, 0.7]) {
    for (let m = 1; m <= 12; m++) {
      let sum = 0;
      for (let k = 0; k < 2 ** m; k++) sum += Math.abs(Array.from({ length: m }, (_, i) => ((k >> i) & 1 ? 1 : -1) * (2 * r) ** i).reduce((a, b) => a + b, 0));
      near(climb(r, m), sum / 2 ** m);
      assert.ok(climb(r, m) >= climb(r, m - 1) - 1e-12);
      if (r < 0.5) assert.ok(climb(r, m) < 1 / (1 - 2 * r));
      else assert.ok(climb(r, m) >= Math.sqrt(m / 3));
    }
  }
});

test("the greatest value of f(y) + σy, compared with many points", () => {
  near(top(0.5, 0), 2 / 3);
  for (const r of [0.3, 0.5, 0.7])
    for (const slope of [-3.7, -1, -0.2, 0, 0.6, 1, 5]) {
      const seen = Math.max(...heights(r, 16).map((v, i) => v + (slope * i) / 2 ** 16));
      assert.ok(top(r, slope) >= seen - 1e-9 && top(r, slope) <= seen + r ** 16 / (2 * (1 - r)) + 1e-9, `${r} ${slope}`);
    }
});

test("squares: every point of the curve is covered, and the number lies between its bounds", () => {
  for (const r of [0.3, 0.5, 0.55, 0.7])
    for (let n = 0; n <= 9; n++) {
      const all = columns(r, n);
      for (let i = 0; i <= 2000; i++) {
        const x = i / 2000;
        const [a, b] = all[Math.min(2 ** n - 1, Math.floor(x * 2 ** n))];
        const y = f(r, x) * 2 ** n;
        assert.ok(y >= a - 1e-6 && y <= b + 1 + 1e-6, `${r} ${n} ${x}`);
      }
      const q = squares(r, n);
      if (r === 0.5) assert.ok(q >= 2 ** n && q <= (n + 3) * 2 ** n);
      if (r > 0.5) assert.ok(q >= (4 * r) ** n / 2 && q <= (1 / (2 * r - 1) + 1 / (2 * (1 - r)) + 2) * (4 * r) ** n);
    }
  near(dimension(0.5), 1);
  near(dimension(0.3), 1);
});
