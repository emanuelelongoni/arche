import assert from "node:assert/strict";
import test from "node:test";
import { FAMILIES, lateLoop, warmth, WIDTHS, apart, back, cord, covers, fading, FILMS, form, granted, grants, margin, note, off, polygon, ridge, runsOut, SAME, SECOND, shorter, strip } from "../../components/study/hands/top-mapping/maps.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`);

test("each form tells the truth, and the pixel 0 has none if the spot keeps its light", () => {
  for (const fades of [false, true])
    for (let p = 0; p <= 20; p++) {
      const f = form(fades, p / 20);
      if (!f) {
        assert.ok(!fades && p === 0);
        continue;
      }
      for (let i = 1; i <= 60; i++) for (let j = 0; j < 60; j++) assert.ok((fades ? fading : ridge)((f.until * j) / 60, f.v + ((f.w - f.v) * (i - (f.w < 1 ? 0.5 : 0))) / 60) < 0.5);
    }
  assert.ok(covers([form(true, 0)!, form(true, 0.4)!]));
  assert.ok(!covers([form(true, 0)!, form(true, 0.6)!]));
  assert.ok(!covers([form(false, 0.01)!]));
});

test("the turning line grants a wish for an open set of times over a compact set, and for one time over the line", () => {
  const wish = { a: 1, b: 3, c: -1, d: 1.2, line: false };
  assert.deepEqual([-0.34, -0.33, 0.39, 0.41].map((t) => grants(0, t, wish)), [false, true, true, false]);
  assert.deepEqual([-0.01, 0, 0.01].map((t) => grants(0, t, { ...wish, line: true })), [false, true, false]);
  // The flash is no film: a neighbourhood of 0 grants the wish at the time 0 only.
  assert.deepEqual([-0.01, 0, 0.01].map((t) => grants(2, t, { a: -1, b: 1, c: -0.5, d: 0.5, line: false })), [false, true, false]);
  assert.equal(FILMS.length, 3);
});

test("the times that grant a wish are found for the settings of the tool", () => {
  const wish = (a: number, b: number, c: number, d: number, line = false) => ({ a, b, c, d, line });
  // sin(0.1) is a little less than 0.1, so a very short time grants this wish.
  const short = granted(1, wish(-0.1, 0.1, -0.1, 0.1));
  assert.ok(short.runs.length === 1 && short.before && short.after && short.runs[0][1] - short.runs[0][0] < 2e-4);
  const wave = granted(1, wish(-0.1, 0.1, -0.2, 0.2)).runs;
  near(wave[0][0], (0.1 - Math.asin(0.2)) / 3, 1e-6);
  const steep = granted(0, wish(-4, -3.5, 1.2, 1.4)).runs;
  near(steep[0][0], -0.35, 1e-6);
  near(steep[0][1], -1.2 / 3.5, 1e-6);
  assert.deepEqual(granted(0, wish(0, 0, -1, 1, true)), { runs: [], zero: true, before: false, after: false });
  assert.deepEqual(granted(2, wish(0, 1, -1.5, 0.5)), { runs: [[-1, 0]], zero: true, before: true, after: false });
  // Against a fine list of times, for many boxes: a time in a run grants the wish, and one outside does not.
  for (let k = 0; k < 600; k++) {
    const a = ((k * 7) % 61) / 10 - 3;
    const w = wish(a, a + ((k * 5) % 23) / 10, ((k * 3) % 29) / 10 - 2, ((k * 3) % 29) / 10 - 2 + 0.2 + ((k * 11) % 17) / 10);
    for (const i of [0, 1, 2]) {
      const { runs } = granted(i, w);
      for (let j = -500; j <= 500; j++) {
        const t = j / 500 + 0.000123;
        if (t > 1 || runs.some(([p, q]) => Math.abs(p - t) < 1e-6 || Math.abs(q - t) < 1e-6)) continue;
        assert.equal(runs.some(([p, q]) => p < t && t < q), grants(i, t, w), JSON.stringify([i, t, w]));
      }
    }
  }
});

test("the wave is judged rightly far from 0 too", () => {
  const wish = (a: number, b: number, c: number, d: number) => ({ a, b, c, d, line: false });
  assert.ok(!grants(1, -1, wish(-8.5, -7.5, -1, 0.9)));
  const w = wish(24, 24, -2, 0.9);
  const { runs } = granted(1, w);
  assert.ok(!runs.some(([p, q]) => p < 0.9 && 0.9 < q));
  for (const b of [w, wish(-8.5, -7.5, -1.5, 0.9), wish(-31, -30.2, -0.7, 1.2), wish(100, 101, -0.5, 1.5)]) {
    const { runs } = granted(1, b);
    for (let j = -500; j < 500; j++) {
      const t = j / 500 + 0.000123;
      if (runs.some(([p, q]) => Math.abs(p - t) < 1e-6 || Math.abs(q - t) < 1e-6)) continue;
      // Against a fine list of places.
      const seen = Array.from({ length: 401 }, (_, k) => Math.sin(b.a + ((b.b - b.a) * k) / 400 + 3 * t));
      if (seen.some((v) => Math.abs(v - b.c) < 1e-5 || Math.abs(v - b.d) < 1e-5)) continue;
      const good = seen.every((v) => b.c < v && v < b.d);
      assert.equal(grants(1, t, b), good, JSON.stringify([t, b]));
      assert.equal(runs.some(([p, q]) => p < t && t < q), good, JSON.stringify([t, b]));
    }
  }
});

test("at the settings of the tool a value at an end is equal to a height or clearly different from it", () => {
  FILMS.forEach(({ at }, i) => {
    for (let j = -200; j <= 200; j++)
      for (let p = -40; p <= 40; p++) {
        const v = at(j / 200)(p / 10);
        const c = Math.round(10 * v) / 10;
        const d = Math.abs(v - c);
        assert.ok(Math.abs(c) > 3 || d < 1e-15 || d > 1e-7, `${i} ${j} ${p} ${d}`);
      }
  });
});

test("a height that is met exactly does not grant the wish", () => {
  const wish = (a: number, b: number, c: number, d: number) => ({ a, b, c, d, line: false });
  assert.ok(!grants(0, 0.7, wish(1, 3, -1, 2.1)));
  assert.ok(!grants(1, -0.3, wish(0.9, 1, 0, 1)));
  assert.ok(!grants(2, 0.35, wish(0.7, 0.7, -1, 0.8)));
  // The wave meets the height 1 over the place 0 only at the time π/6, and this time is left out.
  const { runs } = granted(1, wish(0, 0, -2, 1));
  assert.equal(runs.length, 2);
  near(runs[0][1], Math.PI / 6);
  near(runs[1][0], Math.PI / 6);
  assert.ok(!grants(1, runs[0][1], wish(0, 0, -2, 1)));
});

test("two functions with the same list differ by less than a fifth", () => {
  let list = Array.from({ length: 11 }, () => 5);
  for (let k = 0; k < 400; k++) {
    list = note(list, (7 * k) % 11, (k * k) % 11);
    for (let i = 0; i < 10; i++) assert.ok(Math.abs(list[i] - list[i + 1]) <= 1);
    for (let j = 0; j <= 100; j++) {
      const [lo, hi] = strip(list, j / 100);
      assert.ok(hi - lo <= 0.2 + 1e-9 && hi > lo);
    }
  }
});

test("margins settle or shrink", () => {
  near(margin(0, 60, 0.5, 0.5), margin(0, 30, 0.5, 0.5));
  assert.ok(margin(0, 60, 1, 0.5) < 0.02);
  assert.ok(margin(1, 60, 0.3, 0.2) >= 0.2);
  assert.ok(margin(2, 9, 0.3, 0.5) < 0.01);
  assert.ok(margin(3, 60, 0, 0.5) >= 0.25);
});

test("the greatest radius is found for the settings of the tool", () => {
  near(margin(3, 1, 0.96, 0.4), 0.96);
  for (const [p, e, n] of [[0.05, 0.1, 25], [0.06, 0.1, 16], [0.11, 0.1, 4], [0.24, 0.2, 4], [0.32, 0.4, 25], [0.44, 0.2, 1], [0.45, 0.5, 25]]) assert.ok(margin(3, n, p, e) <= p + 1e-12, `${p}`);
  near(margin(0, 1, 0, 0.5), 0.5);
  near(margin(2, 9, 0, 0.1), Math.asin(0.1) / (256 * Math.PI));
  assert.equal(margin(1, 1, 0.5, 0.9), Infinity);
  // An error that is reached at an end, and one that is larger by 2⁻⁴² and is not reached.
  const more = 2 ** -42;
  near(margin(0, 1, 0.5, 0.5), 0.5);
  assert.equal(margin(0, 1, 0.5, 0.5 + more), Infinity);
  for (const [i, change, at] of [[1, Math.sin(1), 1], [2, 1, 0.5], [3, Math.SQRT2 - 1, 1]]) {
    near(margin(i, 1, 0, change), at);
    assert.equal(margin(i, 1, 0, change + more), Infinity);
  }
  // Against a search on a grid: closer places serve, and some place at the radius does not.
  for (let i = 0; i < 4; i++)
    for (const n of [1, 3, 9])
      for (let q = 0; q <= 100; q += 5)
        for (const e of [0.1, 0.4, 0.9]) {
          const p = q / 100;
          const r = margin(i, n, p, e);
          const { f } = FAMILIES[i];
          let worst = 0;
          for (let k = 1; k <= n; k++) for (let j = 0; j <= 1000; j++) if (Math.abs(j / 1000 - p) < r - 1e-9) worst = Math.max(worst, Math.abs(f(k, j / 1000) - f(k, p)));
          assert.ok(worst < e + 1e-9, `${i} ${n} ${p} ${e}`);
          if (r < Infinity) {
            const reached = [p - r, p + r].filter((y) => y > -1e-9 && y < 1 + 1e-9).some((y) => Array.from({ length: n }, (_, k) => k + 1).some((k) => Math.abs(Math.abs(f(k, Math.min(1, Math.max(0, y))) - f(k, p)) - e) < 1e-6));
            assert.ok(reached, `${i} ${n} ${p} ${e} ${r}`);
          }
        }
});

test("equal heights and different heights are told apart at every setting of the tool", () => {
  FAMILIES.forEach(({ f, most }, i) => {
    for (let k = 1; k <= most; k++) {
      const top = i === 1 ? 1 / k : 1;
      const ends = [f(k, 0), f(k, 1), ...(i === 1 || i === 2 ? [top, -top] : [])];
      for (let q = 0; q <= 100; q++)
        for (let e = -9; e <= 9; e++) {
          if (!e) continue;
          for (const c of ends) {
            const d = Math.abs(f(k, q / 100) + e / 10 - c);
            assert.ok(d < SAME / 100 || d > 1e-7, `${i} ${k} ${q} ${e} ${d}`);
          }
        }
    }
  });
});

test("the polygons come to the bucket that runs out", () => {
  assert.deepEqual(polygon(2).slice(0, 2), [1, -1]);
  assert.ok(apart(10) > apart(40) && apart(60) < 0.05);
  near(runsOut(0.5), 0.25);
  near(apart(6), 2 / (3 * Math.sqrt(3)) - 2 / 9);
  for (let k = 1; k <= 60; k++) {
    const p = polygon(k);
    for (let j = 0; j <= 600; j++) {
      const u = (j / 600) * k;
      const i = Math.min(k - 1, Math.floor(u));
      const gap = runsOut(j / 300) - (p[i] + (p[i + 1] - p[i]) * (u - i));
      assert.ok(gap > -1e-12 && gap <= apart(k) + 1e-12);
    }
  }
});

test("the disc returns in time", () => {
  assert.equal(back(70, 360), 360);
  assert.equal(off(70, 103), 10);
  assert.equal(back(573, 36), 19);
  for (let a = 10; a <= 1800; a += 7) for (const q of [12, 36, 360]) assert.ok(back(a, q) >= 1);
});

test("two pairs of walks are as they are named", () => {
  const most = SECOND.map(({ at }) => Math.max(...Array.from({ length: 2001 }, (_, k) => cord((2 * Math.PI * k) / 2000, at(k / 2000)))));
  assert.ok(most[0] < 1.7);
  near(most[1], 2, 1e-3);
  near(most[2], 2, 1e-9);
  near(shorter(0.1, 2 * Math.PI - 0.1), -0.2);
});

test("every neighbourhood of the nail and the moment 0 contains a warm place", () => {
  for (let s = 5; s <= 150; s++)
    for (const w of WIDTHS)
      for (const c of [1, 7, 25]) {
        const r = s / 100;
        const a = lateLoop(r, (n) => w.at(c / 100, n));
        assert.ok(Math.SQRT2 / a.n < r && (a.n === 1 || Math.SQRT2 / (a.n - 1) >= r));
        assert.ok(a.u > 0 && a.u < w.at(c / 100, a.n) && a.t > 0 && a.t < r && a.value > 0.6, `${r} ${w.name} ${c}`);
      }
  // The spots of the picture: at their edge the temperature is one half.
  for (const u of [0.02, 0.1, 0.2]) near(warmth(u, u * (1 - 4 * u)), 0.5);
});
