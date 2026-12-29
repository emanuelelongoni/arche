import assert from "node:assert/strict";
import test from "node:test";
import { T, digits, near, slopes, wave } from "../../components/study/hands/ana-second-proofs/zigzags.ts";
import * as climbs from "../../components/study/hands/ana-implicit/climbs.ts";
import * as joints from "../../components/study/hands/ana-implicit/joints.ts";
import * as lands from "../../components/study/hands/ana-implicit/lands.ts";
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
