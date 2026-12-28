import assert from "node:assert/strict";
import test from "node:test";
import { best, choose, levelled, lineErrors, tops } from "../../components/study/hands/ana-functions/best.ts";
import { SPEEDS, needed } from "../../components/study/hands/ana-functions/speeds.ts";
import { error, height, outcome, seen, tooMuch, waits, weight, type Family, type Makers, type Wear } from "../../components/study/hands/ana-functions/errors.ts";
import { TURN, angles, area, below, centre, stairs, state } from "../../components/study/hands/ana-inequalities/weights.ts";
import { mean, told } from "../../components/study/hands/ana-inequalities/means.ts";
import { best as bestPairing, better, bill, extremes, fits, partner, size } from "../../components/study/hands/ana-inequalities/products.ts";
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
      const [q, b] = [fits(p), bestPairing(a, p)];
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

test("the three masks: the centre of mass is on the right side of the curve", () => {
  const p = [0.5, 0.3, 0.2];
  let q = [0.7, 0.15, 0.15];
  for (const [i, v] of [[0, 0.9], [1, 0.01], [2, 0.99], [0, 0], [1, 0.3], [2, 0.2]]) {
    q = state(q, i, v);
    near(q.reduce((s, x) => s + x, 0), 1);
    assert.ok(q.every((x) => x > 0.015));
    const c = centre(q.map((x, k) => x / p[k]), p, Math.log);
    near(c.at, 1);
    assert.ok(c.height <= 1e-12);
  }
  const c = centre([-1, 1.5, 2.5], [1 / 9, 4 / 9, 4 / 9], (x) => x * x);
  // a = (-1, 3, 5) and b = (1, 2, 2)
  near(c.at * 9, 15);
  near(c.height * 9, 35);
});

test("the polygon: the regular one is largest, and for seven corners all beads are below the line", () => {
  near(area(angles([0, 360, 720, 1080, 1440, 1800, 2160])), 3.5 * Math.sin((2 * Math.PI) / 7));
  let seed = 11;
  const any = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (const n of [3, 4, 7]) {
    const m = (2 * Math.PI) / n;
    for (let k = 0; k < 500; k++) {
      const t = angles(Array.from({ length: n }, () => any() * TURN * (k % 2 ? 1 : 0.4)).sort((a, b) => a - b));
      near(t.reduce((s, x) => s + x, 0), 2 * Math.PI);
      assert.ok(area(t) <= (n / 2) * Math.sin(m) + 1e-9);
      if (n > 3) assert.ok(t.every((x) => Math.sin(x) <= Math.sin(m) + Math.cos(m) * (x - m) + 1e-9));
      else if (t.some((x) => x > Math.PI)) assert.ok(area(t) <= 1);
    }
  }
});

test("transfers: which lists are spread less, and what convex curves say", () => {
  assert.deepEqual(stairs([1, 7, 4]), [7, 11, 12]);
  assert.ok(below([5, 5, 2], [7, 4, 1]) && !below([7, 4, 1], [5, 5, 2]));
  assert.ok(!below([5, 5, 2], [6, 3, 3]) && !below([6, 3, 3], [5, 5, 2]));
  for (const x of [[4, 4, 4], [5, 5, 2], [6, 3, 3]]) assert.ok(below(x, [6, 4, 2]));
  assert.ok(!below([5, 6, 1], [6, 4, 2]));
  let v = [9, 4, 3, 3, 1];
  for (const [i, j] of [[0, 4], [0, 4], [0, 4], [0, 2], [0, 3]]) {
    const next = v.map((c, k) => (k === i ? c - 1 : k === j ? c + 1 : c));
    assert.ok(below(next, v));
    v = next;
  }
  assert.deepEqual(v, [4, 4, 4, 4, 4]);
});

test("best approximation: the levelled error is a bound from below, and the tables are found again", () => {
  const root = lineErrors(1 / 8, 9 / 8);
  near(root.most, 1 / 8);
  assert.equal(root.worst.length, 3);
  for (let u = 0; u <= 50; u++)
    for (let v = 0; v <= 50; v++) {
      const l = lineErrors(u / 40, v / 40);
      assert.ok(l.most >= 1 / 8 - 1e-12);
      if (u !== 5 || v !== 45) assert.ok(l.most > 1 / 8 + 1e-6 && l.worst.length < 3, `${u} ${v}`);
      let seen = 0;
      for (let i = 0; i <= 400; i++) seen = Math.max(seen, Math.abs(Math.sqrt(i / 400) - u / 40 - ((v - u) / 40) * (i / 400)));
      assert.ok(seen <= l.most + 1e-12 && seen > l.most - 1e-3);
    }
  // What the tool on levelling can meet: each curve and degree reaches its best error by moving the points.
  const curves = [Math.sqrt, (x: number) => Math.abs(x - 0.4), (x: number) => Math.sin(5 * x), Math.exp];
  for (const f of curves)
    for (let n = 0; n <= 3; n++) {
      let at = Array.from({ length: n + 2 }, (_, k) => Math.round((100 * k) / (n + 1)) / 100);
      let before = 0;
      let done = false;
      for (let i = 0; i < 12 && !done; i++) {
        const { h, p } = levelled(f, at);
        at.forEach((t, k) => near(f(t) - p(t), k % 2 ? -h : h, 1e-9));
        assert.ok(Math.abs(h) >= before - 1e-9);
        before = Math.abs(h);
        const all = tops((x) => f(x) - p(x), [0, 1]);
        done = Math.max(...all.map((t) => Math.abs(t.e))) * 0.995 < before;
        const next = choose(all, n + 2);
        assert.ok(next);
        at = next;
      }
      assert.ok(done, `${curves.indexOf(f)} ${n}`);
    }
  const on: [number, number] = [-1, 1];
  const parity = { corner: 1, hill: 1, bend: 0, growth: null };
  const f = { corner: Math.abs, hill: (x: number) => 1 / (1 + 25 * x * x), bend: (x: number) => x * Math.abs(x), growth: Math.exp };
  for (const c of ["corner", "hill", "bend", "growth"] as const)
    SPEEDS[c].forEach((e, n) => {
      // The best polynomial has the symmetry of the function, so the degrees go in pairs.
      const m = parity[c] === null || n % 2 === parity[c] ? n : n + 1;
      const b = best(f[c], m, on);
      assert.ok(b.high - b.low < 1e-3 * b.high, `${c} ${n}`);
      near(e / b.high, 1, 1e-3);
    });
  assert.equal(needed("corner", 0.01), 28);
  assert.equal(needed("corner", 0.001), null);
  for (let n = 0; n < SPEEDS.hill.length; n++) assert.equal(SPEEDS.hill[n] > SPEEDS.corner[n], n >= 2 && n < 18);
});
