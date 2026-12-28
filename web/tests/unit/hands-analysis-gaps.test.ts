import assert from "node:assert/strict";
import test from "node:test";
import { error, height, outcome, seen, tooMuch, waits, weight, type Family, type Makers, type Wear } from "../../components/study/hands/ana-functions/errors.ts";
import { mean, told } from "../../components/study/hands/ana-inequalities/means.ts";
import { best, better, bill, extremes, fits, partner, size } from "../../components/study/hands/ana-inequalities/products.ts";
import { averages, squares } from "../../components/study/hands/ana-inequalities/rain.ts";
import { average, chances, greatestGap, polygon, through } from "../../components/study/hands/ana-functions/imitate.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

const orders = (v: number[]): number[][] => (v.length < 2 ? [v] : v.flatMap((x, i) => orders([...v.slice(0, i), ...v.slice(i + 1)]).map((r) => [x, ...r])));

test("the scale: what is said about a weight in the long run holds in each year", () => {
  for (const m of ["story", "bound"] as Makers[])
    for (const w of ["slow", "like", "fast"] as Wear[])
      for (let c = 0; c <= 300; c += 10) {
        const end = outcome(m, w, c);
        for (let n = 1; n <= 600; n++) {
          const e = seen(m, w, c, n);
          near(e, tooMuch(m, n, weight(w, c, n)), 1e-8);
          assert.ok(e <= height(m, n));
          if (end.kind === "same") near(e, end.by, 1e-9);
          if (end.kind === "exact") assert.equal(e < 1e-9, n >= end.from);
        }
        if (end.kind === "fades") {
          assert.ok(seen(m, w, c, 1e6) < 0.2);
          assert.ok(seen(m, w, c, 1000) > 0);
        }
      }
});

test("waiting times: below one tenth from then on, and not one step before", () => {
  let most = 0;
  for (const f of ["kept", "tents", "powers", "blocks"] as Family[])
    for (let i = 0; i <= 100; i++) {
      const x = i / 100;
      const w = waits(f, x);
      if (f === "powers" && x === 1) {
        assert.equal(w, Infinity);
        continue;
      }
      if (w > 1) assert.ok(error(f, w - 1, x) >= 0.1 - 1e-9, `${f} ${x}`);
      for (let n = w; n < w + 300; n++) assert.ok(error(f, n, x) < 0.1 + 1e-9, `${f} ${x} ${n}`);
      if (f === "kept") {
        most = Math.max(most, w);
        for (let n = 1; n < 50; n++) assert.ok(error(f, n + 1, x) <= error(f, n, x));
      }
    }
  assert.equal(most, 4);
  for (const f of ["tents", "blocks"] as Family[]) assert.ok(waits(f, 0.001) > 900);
  assert.ok(waits("powers", 0.999) > 2000);
});

test("imitating a curve: through the points, and as an average that never overshoots", () => {
  const curves = [[0.2, 0.2, 0.2, 0.9, 0.2, 0.2, 0.2], [0.1, 0.8, 0.2, 0.7, 0.3, 0.9, 0.4], [0, 1, 0, 1, 0, 1, 0]];
  for (const h of curves) {
    for (let m = 2; m <= 19; m++) {
      const p = through(h, m);
      for (let j = 0; j < m; j++) near(p(j / (m - 1)), polygon(h, j / (m - 1)));
      // It is the polynomial through the points: compare with Lagrange's formula.
      const x = 0.123;
      let sum = 0;
      for (let j = 0; j < m; j++) {
        let l = polygon(h, j / (m - 1));
        for (let k = 0; k < m; k++) if (k !== j) l *= (x - k / (m - 1)) / ((j - k) / (m - 1));
        sum += l;
      }
      near(p(x), sum, 1e-6 * Math.max(1, Math.abs(sum)));
    }
    for (const n of [1, 2, 10, 100, 400]) {
      const p = average(h, n);
      for (let i = 0; i <= 50; i++) assert.ok(p(i / 50) >= Math.min(...h) - 1e-12 && p(i / 50) <= Math.max(...h) + 1e-12);
      near(p(0), h[0], 1e-12);
      near(p(1), h[6], 1e-12);
    }
    assert.ok(greatestGap(h, through(h, 19)).gap > greatestGap(h, average(h, 400)).gap);
  }
  const p = chances(100, 0.3);
  near(p.reduce((s, v) => s + v, 0), 1, 1e-12);
  near(p.reduce((s, v, k) => s + v * (k / 100 - 0.3) ** 2, 0), 0.21 / 100, 1e-12);
});

test("the ladder of means: known steps, always upwards, and never at the ends", () => {
  near(mean([1, 4], -1), 1.6);
  near(mean([1, 4], 0), 2);
  near(mean([1, 4], 2), Math.sqrt(8.5));
  near(mean([10, 20], -1), 40 / 3);
  for (const p of [[10, 20, 14, 8, 18], [8, 8, 8, 8, 30], [5, 30, 5, 30, 5], [14, 15, 16, 15, 14]]) {
    let last = Math.min(...p);
    for (let r = -20; r <= 20; r += 0.5) {
      const m = mean(p, r);
      assert.ok(m > last, `${p} ${r}`);
      last = m;
    }
    assert.ok(last < Math.max(...p));
    near(mean(p, 1e-7), mean(p, 0), 1e-4);
  }
  assert.equal(told(40 / 3), "about 13.33");
  assert.equal(told(15), "15");
});

test("the receipt: the numbers in the text, and no better swap exactly at the highest bill", () => {
  assert.deepEqual(extremes([2, 3, 5, 9], [1, 2, 4, 6]), [43, 82]);
  for (const a of [[2, 3, 5, 9], [2, 5, 5, 9], [-3, 2, 5, 9]])
    for (const b of orders([1, 2, 4, 6])) {
      const [least, most] = extremes(a, b);
      assert.ok(least <= bill(a, b) && bill(a, b) <= most);
      assert.equal(better(a, b) === null, bill(a, b) === most);
    }
});

test("the best partner: size 1, reaches the size of the list, and nothing on the curve is better", () => {
  for (const a of [[3, 2], [4, 1], [2, 2]])
    for (let p = 1.25; p <= 8; p += 0.25) {
      const [q, b] = [fits(p), best(a, p)];
      near(size(b, q), 1);
      near(bill(a, b), size(a, p));
      for (let i = 0; i <= 200; i++) {
        near(size(partner(i / 200, q), q), 1);
        assert.ok(bill(a, partner(i / 200, q)) <= size(a, p) + 1e-9);
      }
    }
});

test("rain on eight days: the numbers in the text, and always below four times", () => {
  near(squares([1, 0, 0, 0, 0, 0, 0, 0]).averages, Math.PI ** 2 / 6);
  near(averages([1], 4)[3], 0.25);
  const times = (r: number[]) => squares(r).averages / squares(r).rain;
  const fading = (n: number) => Array.from({ length: n }, (_, i) => 1 / Math.sqrt(i + 1));
  near(times(fading(8)), 2.37, 0.005);
  near(times(fading(100)), 2.91, 0.005);
  near(times(fading(1000)), 3.19, 0.005);
  near(times([1, 0.592, 0.43, 0.338, 0.278, 0.235, 0.202, 0.177]), 2.45, 0.005);
  let seed = 7;
  for (let k = 0; k < 2000; k++) {
    const r = Array.from({ length: 8 }, () => (seed = (seed * 16807) % 2147483647) / 2147483647);
    assert.ok(times(r) < 2.46);
  }
});
