import assert from "node:assert/strict";
import test from "node:test";
import { T, digits, near, slopes, wave } from "../../components/study/hands/ana-second-proofs/zigzags.ts";
import { GOALS, climb, member, terms, usual } from "../../components/study/hands/top-most/climbs.ts";
import { closes, steps } from "../../components/study/hands/top-most/crowd.ts";
import { answer, balance, fractions, over, sums, way, type Turn } from "../../components/study/hands/top-most/shares.ts";
import { ROWS, wait } from "../../components/study/hands/top-most/stage.ts";
import { pieces, room, GRID, type P } from "../../components/study/hands/top-most/thin.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} ${b}`);

test("each thin set goes through the middle, and in each disc there is a disc off it", () => {
  for (let n = 0; n < 24; n++) {
    assert.equal(room(n, [0, 0], 0.01), "met");
    for (let i = 0; i < 12; i++) {
      // Discs of radius 0.1 anywhere: one of radius 0.01 inside them is free.
      const c: P = [Math.round(70 * Math.cos(i)) / 100, Math.round(70 * Math.sin(i)) / 100];
      const inner = Array.from({ length: 169 }, (_, k): P => [c[0] + ((k % 13) - 6) / 100, c[1] + (Math.floor(k / 13) - 6) / 100]);
      assert.ok(inner.some((p) => room(n, p, 0.01) === "free"), `${n} ${i}`);
    }
    // The picture shows the corners that are tested: they are whole tenths of its unit.
    for (const [x, y] of pieces(n).lines.flat()) assert.ok([x, y].every((v) => Math.abs(v * GRID - Math.round(v * GRID)) < 1e-6));
  }
  assert.equal(room(0, [0.9, 0], 0.2), "outside");
  // 72² + 54² = 90²: with the radius 10 the rim touches the rim of the large disc.
  assert.deepEqual([9, 10, 11].map((r) => room(1, [-0.72, 0.54], r / 100)), ["free", "outside", "outside"]);
  assert.equal(room(3, [0.03, 0.04], 0.05), "met");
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
