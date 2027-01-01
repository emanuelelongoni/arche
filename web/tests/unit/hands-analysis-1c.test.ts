import assert from "node:assert/strict";
import test from "node:test";
import { guesses, lens, long } from "../../components/study/hands/ana-contract/bend.ts";
import { corners, lies, still, type Frames, type Vec } from "../../components/study/hands/ana-contract/copier.ts";
import { LAWS, N, correct, drawn, filling, gap, time, wait } from "../../components/study/hands/ana-contract/films.ts";
import { apart, move, stay } from "../../components/study/hands/ana-contract/hall.ts";
import { across, step, verdict } from "../../components/study/hands/ana-contract/swap.ts";
import { climb, tent } from "../../components/study/hands/ana-contract/tents.ts";

const upTo = (a: number, b: number) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);
const lists = <T>(from: T[], n: number): T[][] => (n ? lists(from, n - 1).flatMap((l) => from.map((x) => [...l, x])) : [[]]);

test("the copier: every sheet comes from the one before, and the last picture lies where it is said", () => {
  const some: Vec[] = [[0, 0], [8, 0], [4, 8], [2, 3], [8, 8]];
  for (const frames of lists(some, 3) as Frames[]) {
    // One more round is three half copies of the sheet before.
    const next = corners(frames, 3).map((v) => v.join()).sort();
    const by = frames.flatMap(([a, b]) => corners(frames, 2).map(([x, y]) => [a / 16 + x / 2, b / 16 + y / 2].join())).sort();
    assert.deepEqual(next, by);
    for (const f of frames) still(f).forEach((c, i) => near(f[i] / 16 + c / 2, c));
    const [p, q] = frames.map(still);
    const far = corners(frames, 7).map(([x, y]) => {
      if (lies(frames) === "point") return Math.hypot(x - p[0], y - p[1]);
      if (lies(frames) === "plane") return 0;
      const s = frames.map(still).find((v) => v[0] !== p[0] || v[1] !== p[1])!;
      return Math.abs((x - p[0]) * (s[1] - p[1]) - (y - p[1]) * (s[0] - p[0])) / Math.hypot(s[0] - p[0], s[1] - p[1]);
    });
    assert.ok(Math.max(...far) < 2 ** -6, JSON.stringify([frames, q]));
  }
});

test("the lens is undone up to 8/9, and farther out the walk leaves the disc", () => {
  for (const a of upTo(-50, 50)) for (const b of upTo(-50, 50)) {
    const y: Vec = [a / 50, b / 50];
    if (long(y) > 1) continue;
    const { walk, left } = guesses(y);
    assert.equal(left, long(y) > 8 / 9);
    if (!left) lens(walk.at(-1)!).forEach((c, i) => near(c, y[i], 1e-10));
  }
});

test("tents: the walk solves the equation, and 1/4 gives an arch", () => {
  for (const twentieths of upTo(-19, 22)) for (const i of upTo(0, 64)) {
    const [c, x] = [twentieths / 20, i / 64];
    near(climb(c, 6, x), tent(x) + c * climb(c, 5, (2 * x) % 1));
    if (Math.abs(c) < 1) assert.ok(Math.abs(climb(c, 40, x) - climb(c, 5, x)) <= Math.abs(c) ** 5 / (2 * (1 - Math.abs(c))) + 1e-9);
  }
  for (const i of upTo(0, 128)) near(climb(0.25, 40, i / 128), (2 * i * (128 - i)) / 128 ** 2);
  assert.ok(climb(1, 10, 1 / 3) > 3.33 && climb(1.1, 10, 1 / 3) > climb(1.1, 9, 1 / 3));
});

test("chairs: if any two people come closer, exactly one has not moved", () => {
  for (const chairs of [[0, 1, 3, 7], [0, 4, 6, 7], [0, 1, 2, 3], [0, 2]]) {
    let held = 0;
    for (const to of lists(upTo(0, chairs.length - 1), chairs.length)) {
      const h = { chairs, to };
      const bad = chairs.some((c, i) => chairs.some((d, j) => i !== j && Math.abs(chairs[to[i]] - chairs[to[j]]) >= Math.abs(c - d)));
      assert.equal(!!apart(h), bad);
      if (bad) continue;
      held++;
      assert.equal(stay(h).length, 1);
      assert.equal(move(h, stay(h)[0]), 0);
      if (chairs.join() === "0,1,2,3") assert.equal(new Set(to).size, 1);
    }
    assert.ok(held >= chairs.length);
  }
});

test("two steps: what is said of the powers agrees with their factors", () => {
  for (const a of upTo(-20, 20)) for (const t of upTo(-20, 20)) {
    const b = t / 20;
    // T^n is diagonal or crosswise; its factor is its largest entry.
    const factor = (n: number) => {
      const [p, q] = [[1, 0], [0, 1]].map((v) => upTo(1, n).reduce((w) => step(a, b, w), v));
      return Math.max(...p.map(Math.abs), ...q.map(Math.abs));
    };
    const v = verdict(a, t);
    if (v === "one") assert.ok(factor(1) < 1);
    if (v === "two") assert.ok(factor(1) >= 1 && factor(2) < 1);
    if (v === "all") assert.ok(upTo(-3, 3).every((y) => step(a, b, [a * y, y]).every((c, i) => Math.abs(c - [a * y, y][i]) < 1e-9)));
    if (v === "turn") across(a, b, 4)[4].forEach((c) => near(c, 1));
    if (v === "all" || v === "turn" || v === "none") assert.ok(upTo(1, 12).every((n) => factor(n) > 1 - 1e-9));
  }
});

test("films: corrections lead to the true film, and for the bucket to the one that waits", () => {
  const fact = (k: number): number => (k ? k * fact(k - 1) : 1);
  for (const law of LAWS.slice(0, 2)) for (const knots of [[1, 2.5, 0.5, 3, 2], [4, 4, 4, 4, 4], [-1, 4, -1, 4, -1], [0, 0, 0, 0, 0]]) {
    const real = upTo(0, N).map((i) => law.real!(time(i)));
    let x = drawn(knots);
    const start = gap(x, real);
    for (const k of upTo(1, 9)) {
      x = correct(law, x);
      assert.ok(gap(x, real) <= (2 ** k / fact(k)) * start + 1e-3);
    }
  }
  const values = [0, 0.25, 2, 4];
  for (const knots of lists(values, 5)) {
    let x = drawn(knots);
    for (let k = 0; k < 30; k++) x = correct(LAWS[2], x);
    const c = wait(knots);
    assert.ok(gap(x, upTo(0, N).map((i) => filling(c)(time(i)))) < 0.05, `${knots} ${c}`);
  }
});
