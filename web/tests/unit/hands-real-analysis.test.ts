import assert from "node:assert/strict";
import test from "node:test";
import { T, digits, near, slopes, wave } from "../../components/study/hands/ana-second-proofs/zigzags.ts";
import * as ends from "../../components/study/hands/ana-ends/ends.ts";
import * as flux from "../../components/study/hands/ana-flux/fields.ts";
import * as mass from "../../components/study/hands/ana-averages/mass.ts";
import * as climbs from "../../components/study/hands/ana-implicit/climbs.ts";
import * as joints from "../../components/study/hands/ana-implicit/joints.ts";
import * as lands from "../../components/study/hands/ana-implicit/lands.ts";
import * as shapes from "../../components/study/hands/ana-second-order/shapes.ts";
import * as water from "../../components/study/hands/ana-second-order/water.ts";
import * as ways from "../../components/study/hands/ana-second-order/ways.ts";
import { GOALS, climb, member, terms, usual } from "../../components/study/hands/top-most/climbs.ts";
import { closes, steps } from "../../components/study/hands/top-most/crowd.ts";
import { answer, balance, fractions, over, sums, way, type Turn } from "../../components/study/hands/top-most/shares.ts";
import { ROWS, wait } from "../../components/study/hands/top-most/stage.ts";
import { away, room, type P } from "../../components/study/hands/top-most/thin.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} ${b}`);

test("each thin set goes through the middle, and in each disc there is a disc off it", () => {
  for (let n = 0; n < 24; n++) {
    assert.equal(room(n, [0, 0], 0.01), "met");
    for (let i = 0; i < 12; i++) {
      // Discs of radius 0.2 anywhere: one of radius 0.01 inside them is free.
      const c: P = [0.7 * Math.cos(i), 0.7 * Math.sin(i)];
      const inner = Array.from({ length: 400 }, (_, k): P => [c[0] + 0.0095 * ((k % 20) - 10), c[1] + 0.0095 * (Math.floor(k / 20) - 10)]);
      assert.ok(inner.some((p) => away(n, p) > 0.01), `${n} ${i}`);
    }
  }
  assert.equal(room(0, [0.9, 0], 0.2), "outside");
});

test("a place is reached exactly if some stride of the crowd leads there", () => {
  for (let w = 1; w <= 100; w += 3)
    for (let place = 0.05; place < 40; place += 0.37) {
      const some = Array.from({ length: 40 }, (_, i) => i + 1).some((n) => place / n >= 1 - 1e-9 && place / n <= 1 + w / 100 + 1e-9);
      assert.equal(steps(w, place) > 0, some, `${w} ${place}`);
      if (place >= closes(w)) assert.ok(some);
    }
});

test("how long a point waits, compared with the functions themselves", () => {
  for (const row of ROWS)
    for (const x of [0, 0.05, 0.3, 0.5, 0.77, 0.9, 1])
      for (const e of [0.05, 0.2, 0.5]) {
        const good = (N: number) => {
          const v = Array.from({ length: 500 }, (_, i) => row.f(N + i, x));
          return Math.max(...v, row.limit(x)) - Math.min(...v, row.limit(x)) <= e + 1e-9;
        };
        const N = wait(row, x, e);
        assert.ok(good(N), `${row.name} ${x} ${e} ${N}`);
        if (N > 1) assert.ok(!good(N - 1), `${row.name} ${x} ${e} ${N}`);
      }
});

test("the chords of the sum of zigzags have the slopes that the digits say", () => {
  for (const [p, q] of [[1, 3], [1, 5], [0, 1], [5, 7]]) {
    const d = digits(p, q, 16);
    slopes(d).forEach((s, m) => {
      const a = Math.floor((p * 2 ** m) / q) / 2 ** m;
      close(s, (T(a + 2 ** -m) - T(a)) * 2 ** m, 1e-6);
    });
  }
  assert.deepEqual([near(0.3), near(0.75), near(-2)].map((v) => Math.round(v * 100)), [30, 25, 0]);
  const w = wave(0.2, 0.05);
  for (let x = 0; x < 1; x += 0.013) {
    close(w.slope(x), (w.f(x + 1e-6) - w.f(x - 1e-6)) / 2e-6, 1e-5);
    assert.ok(Math.abs(w.slope(x)) <= w.most + 1e-3);
  }
});

test("a finite turn is enough for either player", () => {
  let turns: Turn[] = [{ who: "you", heads: 500, tails: 500 }];
  for (let i = 0; i < 6; i++) {
    const [h, n] = sums(turns);
    const mine = answer(h, n, i % 2 === 0);
    turns = [...turns, mine];
    const [h2, n2] = sums(turns);
    assert.ok(i % 2 === 0 ? h2 / n2 >= 0.99 : h2 / n2 <= 0.01);
    // One result less would not do.
    if (i % 2 === 0) assert.ok((h2 - 1) / (n2 - 1) < 0.99);
    else assert.ok(h2 / (n2 - 1) > 0.01);
    turns = [...turns, balance(h2, n2)];
    const [h3, n3] = sums(turns);
    assert.equal(2 * h3, n3);
  }
  const line = way(turns);
  assert.ok(line.every(([n, s], i) => s >= -1e-9 && s <= 1 + 1e-9 && (!i || n >= line[i - 1][0] - 1e-6)));
});

test("the umbrellas stand over the fractions, and shrink", () => {
  const list = fractions(400);
  assert.deepEqual(list.slice(0, 7).map(([p, q]) => `${p}/${q}`), ["0/1", "1/1", "1/2", "1/3", "2/3", "1/4", "3/4"]);
  assert.equal(new Set(list.map(([p, q]) => p / q)).size, 400);
  for (let i = 0; i < 40; i++) for (let m = 0; m < 12; m++) assert.ok(over(list[i][0] / list[i][1], m, list) > 0);
  // Once wet, always wet.
  for (let x = 0; x < 1; x += 0.0137) for (let m = 0; m < 12; m++) if (!over(x, m, list)) assert.equal(over(x, m + 1, list), 0);
});

test("walls: halving doubles the way up, and only the wall at the hole goes on", () => {
  close(usual(1, 0.5) + climb(1, 0.5), 1.5);
  for (const [x, y] of [[0.5, 0.25], [-0.3, 0.7]]) {
    close(climb(x / 2, y / 2), 2 * climb(x, y));
    close(usual(x / 2, y / 2), usual(x, y) / 2);
  }
  for (const goal of GOALS) {
    const late = terms(member(goal, 24), member(goal, 25), 9);
    late.forEach((t) => (Math.abs(t.p / t.q - goal.x) < 1e-9 ? assert.equal(t.jump, 1) : assert.ok(t.jump < 0.001)));
    assert.equal(late.some((t) => t.jump === 1), goal.hole);
  }
});

test("the arm: slopes, corrections with one matrix, and the stretched arm", () => {
  const at: joints.P = [0.3, 1.1];
  const m = joints.slope(at);
  for (const i of [0, 1]) {
    const by = joints.hand([at[0] + (i ? 0 : 1e-6), at[1] + (i ? 1e-6 : 0)]);
    [0, 1].forEach((r) => close((by[r] - joints.hand(at)[r]) / 1e-6, m[r][i], 1e-5));
  }
  let x: joints.P = [0, Math.PI / 2];
  const begin = x;
  for (let i = 0; i < 40; i++) x = joints.correct(x, begin, [1.1, 1])!;
  assert.ok(joints.off(x, [1.1, 1]) < 1e-9);
  assert.equal(joints.correct([0, 0], [0, 0], [1.9, 0]), null);
  close(joints.bend(0, 1 / 250), 7.25, 0.02);
});

test("curves: the way runs along the zeros, and the slope is right", () => {
  for (const land of lands.LANDS)
    for (let i = 0; i <= 50; i++) {
      const [x, y] = land.way(land.from + ((land.to - land.from) * i) / 50);
      close(land.f(x, y), 0, 1e-9);
      const [p, q] = land.slope(x, y);
      close((land.f(x + 1e-6, y) - land.f(x - 1e-6, y)) / 2e-6, p, 1e-6);
      close((land.f(x, y + 1e-6) - land.f(x, y - 1e-6)) / 2e-6, q, 1e-6);
    }
  const v = lands.beside(lands.LANDS[0], 0.6, 0.8, 0.01)!;
  close(v, Math.sqrt(1 - 0.61 ** 2));
  assert.deepEqual([lands.roots(-4, 3), lands.roots(-4, 4), lands.roots(-4, 5)], [[1, 3], [2], []]);
});

test("the path is highest where it touches, and a price is the gain for a small step of the fence", () => {
  const all = Array.from({ length: 4001 }, (_, i) => -2 + i / 1000);
  const top = all.reduce((a, b) => (climbs.height(b, climbs.path(b)) > climbs.height(a, climbs.path(a)) ? b : a));
  assert.ok(climbs.angle(top) < 0.2 && Math.abs(climbs.steep(top)) < 2);
  const [now, wider] = [climbs.meadow([3, 1], 2, 2), climbs.meadow([3, 1], 2.0001, 2)];
  assert.deepEqual([now.at, now.prices, now.least], [[2, 1], [2, 0], 1]);
  close((now.least - wider.least) / 0.0001, now.prices[0], 1e-3);
});

test("each line has its hollow, and the form on the unit circle has the values that are shown", () => {
  for (const angle of [5, 30, 60, 85]) {
    const w = shapes.width(angle);
    assert.ok(shapes.along(angle, 0.999 * w) > 0 && shapes.along(angle, 1.001 * w) < 0 && shapes.along(angle, -w) > 0);
  }
  assert.equal(shapes.width(0), Infinity);
  for (const f of [[1, 2, 1], [2, -1, 3], [-1, 1, -4], [1, 1, 1], [0, 0, 0]] as shapes.Form[]) {
    const all = Array.from({ length: 3600 }, (_, i) => shapes.value(f, (i * Math.PI) / 1800));
    close(Math.min(...all), shapes.range(f)[0], 1e-4);
    close(Math.max(...all), shapes.range(f)[1], 1e-4);
    for (const p of f[0] || f[1] ? shapes.contour(f, 2, 3).flat() : []) close(f[0] * p[0] ** 2 + 2 * f[1] * p[0] * p[1] + f[2] * p[1] ** 2, 2, 1e-9);
  }
  assert.deepEqual([[1, 2, 1], [2, -1, 3], [-1, 1, -4], [1, 1, 1]].map((f) => shapes.kind(f as shapes.Form)), ["pass", "pit", "peak", "silent"]);
});

test("the way out of the hollow: the farther, the lower, and never down to 1", () => {
  let before = Infinity;
  for (let y = 1; y <= 100; y++) {
    const [u, top] = ways.summit(y);
    assert.ok(top > 1 && top < before && top >= ways.land(1 + u + 1e-4, y) && top >= ways.land(1 + u - 1e-4, y));
    close(ways.land(1 + ways.down(y), y), 0, 1e-6);
    before = top;
  }
});

test("the well: no pull is left at the best place, and a wide angle keeps the well in the village", () => {
  const all: ways.P[] = [[1.2, 1.4], [6.6, 1.8], [3.2, 6.4]];
  const x = ways.best(all);
  close(Math.hypot(...ways.sum(ways.pulls(x, all))), 0, 1e-6);
  for (const d of [[0.1, 0], [0, 0.1], [-0.1, 0.1]]) assert.ok(ways.total([x[0] + d[0], x[1] + d[1]], all) > ways.total(x, all));
  assert.deepEqual(ways.best([[3, 3], [6, 3.5], [0.5, 3.6]]), [3, 3]);
});

test("the water: each corner changes the count as its ring says, and at the end it is 2 or 0", () => {
  for (let seed = 1; seed < 40; seed++)
    for (const [make, chi] of [[water.island, 2], [water.ring, 0]] as const) {
      const w = make(seed);
      assert.equal(new Set(w.height).size, w.height.length);
      let before = 0;
      for (let k = 1; k <= w.height.length; k++) {
        const [c, e, t] = water.flooded(w, k);
        assert.equal(c - e + t - before, water.change(water.lower(w, w.height.indexOf(k))));
        before = c - e + t;
      }
      assert.equal(before, chi);
    }
});

test("the dust: its share near a grain, and the pieces that are drawn have the right length", () => {
  close(mass.dustTo(1), 0.5);
  close(mass.dustTo(mass.piece(1)), 0.25);
  const [inside, edge] = mass.GRAINS;
  assert.ok(mass.share(inside, 2 ** -16) > 0.99);
  for (let k = 3; k < 17; k++) assert.ok(mass.share(edge, 2 ** -k) <= 0.5 + 1e-9);
  assert.ok(mass.share(edge, 2 ** -16) > 0.49);
  const drawn = mass.pieces(0, 1, 1e-4).reduce((s, [a, b]) => s + b - a, 0);
  assert.ok(drawn >= 0.5 && drawn < 0.51);
});

test("the greedy choice is disjoint, and three times as large it covers all", () => {
  for (let seed = 1; seed < 60; seed++) {
    const all = mass.discs(seed);
    const { by, taken } = mass.choose(all, 99);
    assert.ok(!by.includes(-1));
    for (const a of taken) for (const b of taken) assert.ok(a === b || !mass.meet(all[a], all[b]));
    all.forEach((d, i) => {
      const c = all[taken[by[i]]];
      assert.ok(Math.hypot(d.x - c.x, d.y - c.y) + d.r <= 3 * c.r + 1e-9);
    });
  }
});

test("the coins: the ratio is the one of the text, and in the long run it finds the coin", () => {
  close(2 ** (7 * Math.log2(1.2) + 3 * Math.log2(0.8)), 1.8346, 1e-3);
  const { path, heads } = mass.ratios(4, 50, 0.6, true);
  close(path[50], heads * Math.log2(1.2) + (50 - heads) * Math.log2(0.8));
  const right = Array.from({ length: 200 }, (_, s) => mass.ratios(s + 1, 2000, 0.6, s % 2 === 0).path[2000] > 0 === (s % 2 === 0));
  assert.ok(right.every(Boolean));
});

test("the staircase, the shade and the bent square", () => {
  assert.equal(mass.height(mass.digits(81, 5)).at, 0.5);
  close(mass.height(mass.digits(60, 5)).at, 1 / 3, 0.03);
  const c = mass.corners(5);
  for (const k of [0, 2, 81, 100, 162, 200]) {
    const i = c.findIndex(([x]) => x >= k / 243 - 1e-12);
    const [[a, u], [b, v]] = [c[Math.max(0, i - 1)], c[i]];
    close(b - a < 1e-12 ? v : u + ((v - u) * (k / 243 - a)) / (b - a), mass.height(mass.digits(k, 5)).at, 1e-9);
  }
  assert.ok(c.every(([x, y], i) => !i || (x >= c[i - 1][0] && y >= c[i - 1][1])));
  close(mass.climb(1), 1);
  for (let k = 5; k <= 80; k++) {
    const dark = mass.shade(mass.climb, k / 10);
    assert.ok(dark.reduce((s, [a, b]) => s + b - a, 0) <= 10 / k + 0.002);
    for (const [a, b] of dark) assert.ok(mass.climb(b) - mass.climb(a) >= (k / 10) * (b - a) - 0.01);
  }
  assert.equal(mass.shade(mass.climb, 6.4).length, 0);
  close(mass.image(0.3, 1e-4) / 1e-8, Math.exp(0.6), 1e-3);
});

test("work along a way, and the sum over cells", () => {
  const [a, b]: flux.P[] = [[-1.8, -0.8], [1.8, -0.8]];
  const on = (k: number, m: flux.P) => flux.work(flux.FIELDS[k].at, flux.through(a, m, b));
  close(on(0, [0.3, 1.5]), 2.16, 1e-6);
  assert.ok(Math.abs(on(1, [0, 1.2]) - on(1, [0, -1.6])) > 1);
  close(on(2, [0, -1.6]) - on(2, [0, 1.2]), 2 * Math.PI, 1e-4);
  close(on(2, [0.4, 0.9]), on(2, [0, 1.2]), 1e-4);
  for (const cells of [[5], [0, 1, 4], [0, 1, 2, 4, 6, 8, 9, 10], [3, 12], Array.from({ length: 16 }, (_, i) => i)]) {
    const inside = cells.reduce((s, c) => s + flux.turn(c % 4, Math.floor(c / 4)), 0);
    assert.equal(flux.border(new Set(cells)).reduce((s, e) => s + e.work, 0), inside);
  }
});

test("the planimeter measures a lake if the pole stands outside", () => {
  const { A, B, M } = flux;
  for (const { shore } of flux.LAKES) for (let t = 0; t < 1; t += 0.01) assert.ok(Math.hypot(...shore(t)) < A + B && Math.hypot(...shore(t)) > B - A);
  for (const { shore } of flux.LAKES.slice(0, 2)) close(B * flux.roll(shore, 1), flux.area(shore), 1e-3);
  const { shore } = flux.LAKES[2];
  close(B * flux.roll(shore, 1) + Math.PI * (A * A + B * B - 2 * B * M), flux.area(shore), 1e-3);
});

test("the planet, the hollow ball and the pulse", () => {
  close(flux.pull(1, 0.55, 4), 1);
  close(flux.pull(2, 0.55, 4), 0.25);
  close(flux.pull(0.5, 0.55, 1), 0.5);
  assert.ok(flux.pull(0.55, 0.55, 3) > 1);
  const [r, s] = flux.chord([0.3, 0.4], 0.7);
  close(Math.hypot(0.3 + r * Math.cos(0.7), 0.4 + r * Math.sin(0.7)), 1);
  close(Math.hypot(0.3 - s * Math.cos(0.7), 0.4 - s * Math.sin(0.7)), 1);
  close(flux.gathered(-1), 0);
  for (const x of [-0.8, 0, 0.5]) close((flux.gathered(x + 1e-5) - flux.gathered(x - 1e-5)) / 2e-5, flux.pulse(x), 1e-8);
});

test("a push, the tones of a rope, and the hanging chain", () => {
  close(ends.gives(0, 1 / 7, 3 / 7), Math.log(2) / 3);
  close(ends.gives(0, 3 / 7, 1 / 7), Math.log(2) / 3);
  close(ends.gives(1, 0.25, 0.5), 0.125);
  for (const [n, t] of [[1, 5.0346], [2, 20.5187], [3, 46.3462], [4, 82.509]]) close(ends.tone(0, n), t, 2e-3);
  for (const n of [1, 2, 3, 4]) close(ends.tone(1, n), (n * Math.PI) ** 2, 1e-3);
  const run = ends.shot(1, 30);
  close(run[400].u, Math.sin(Math.sqrt(30) / 2) / Math.sqrt(30), 1e-4);
  for (const z of ends.ZEROS) close(ends.chain(z), 0, 1e-6);
});

test("shares in the tones", () => {
  for (const [k, { at, share, square }] of ends.SHAPES.entries()) {
    const N = 4000;
    const mean = (f: (x: number) => number) => Array.from({ length: N }, (_, i) => f((i + 0.5) / N)).reduce((a, b) => a + b, 0) / N;
    close(mean((x) => at(x) ** 2), square, 1e-6);
    for (const n of [1, 2, 3, 4, 5]) close(2 * mean((x) => at(x) * Math.sin(n * Math.PI * x)), share(n), 1e-5);
    assert.ok(ends.left(k, 25) < 0.02 && ends.left(k, 25) >= 0);
  }
});
