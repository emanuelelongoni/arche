import assert from "node:assert/strict";
import test from "node:test";
import { above, blind, borders, factor, legendre } from "../../components/study/hands/ana-sphere/legendre.ts";

const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);

test("the polynomials, by their formulas", () => {
  for (const t of [-1, -0.3, 0, 0.5, 1]) {
    near(legendre(0, t), 1);
    near(legendre(2, t), (3 * t * t - 1) / 2);
    near(legendre(3, t), (5 * t ** 3 - 3 * t) / 2);
    near(legendre(4, t), (35 * t ** 4 - 30 * t * t + 3) / 8);
  }
});

test("the integral above a height, against a sum", () => {
  const n = 4000;
  for (let l = 0; l <= 6; l++)
    for (const c of [-0.4, 0, 0.3, 0.9]) {
      let sum = 0;
      for (let i = 0; i < n; i++) sum += (legendre(l, c + ((1 - c) * (i + 0.5)) / n) * (1 - c)) / n;
      near(above(l, c), sum, 1e-5);
    }
});

test("the average over a window that lies aslant is the factor times the value at its centre", () => {
  const n = 400;
  for (const [l, size, at] of [[1, 90, 60], [2, 50, 35], [3, 40, 110], [4, 75, 20], [6, 30, 80]]) {
    const [a, b] = [(size * Math.PI) / 180, (at * Math.PI) / 180];
    const c = Math.cos(a);
    let sum = 0;
    for (let i = 0; i < n; i++)
      for (let j = 0; j < n; j++) {
        const h = c + ((1 - c) * (i + 0.5)) / n;
        sum += legendre(l, h * Math.cos(b) + Math.sqrt(1 - h * h) * Math.cos((2 * Math.PI * j) / n) * Math.sin(b));
      }
    near(sum / n ** 2, factor(l, c) * legendre(l, Math.cos(b)), 1e-4);
  }
});

test("the borders of the strips, and the windows that miss an order", () => {
  for (let l = 0; l <= 6; l++) {
    assert.equal(borders(l).length, l);
    borders(l).forEach((t) => near(legendre(l, t), 0));
    assert.equal(blind(l).length, Math.floor(l / 2));
    blind(l).forEach((s) => near(factor(l, Math.cos((s * Math.PI) / 180)), 0));
  }
  near(blind(3)[0], (Math.acos(1 / Math.sqrt(5)) * 180) / Math.PI);
  near(blind(4)[0], 90);
});
