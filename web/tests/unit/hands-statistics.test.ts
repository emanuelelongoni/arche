import assert from "node:assert/strict";
import test from "node:test";
import { first, kept, last, promise } from "../../components/study/hands/prob-evidence/table.ts";
import { BASKETS, READINGS, better, logFortune, pValue, price, steepest, worth } from "../../components/study/hands/prob-evidence/tests.ts";
import { LAWS, hill, top } from "../../components/study/hands/prob-families/laws.ts";
import { answer, logChance, sigma, type Pupil } from "../../components/study/hands/prob-families/sigma.ts";
import { quotient, repaired, seen } from "../../components/study/hands/prob-families/study.ts";
import { column, freedom, shortest, square, together, walked, type Plan } from "../../components/study/hands/prob-line/plan.ts";
import { PLACES, Q, asFar, beyond3, compare, height, rest, slope, spread } from "../../components/study/hands/prob-line/points.ts";
import { heads, rho, wrongWins } from "../../components/study/hands/prob-statistics/duel-odds.ts";
import { after, before, listed, mean } from "../../components/study/hands/prob-statistics/prior.ts";
import { averaged, judge } from "../../components/study/hands/prob-statistics/rule.ts";
import { F, farthest } from "../../components/study/hands/prob-statistics/stairs.ts";
import { errors } from "../../components/study/hands/prob-statistics/truth.ts";

const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) <= e, `${x} is not near ${y}`);
const dot = (a: number[], b: number[]) => a.reduce((s, x, i) => s + x * b[i], 0);
const SIDES = [-1, 0, 1];
const plans = (n: number): Plan[] => (n ? plans(n - 1).flatMap((p) => SIDES.flatMap((a) => SIDES.map((b): Plan => [...p, [a, b]]))) : [[]]);

test("all plans with two to four weighings: unbiased, in the space of the columns, and nothing is shorter", () => {
  for (const n of [2, 3, 4])
    for (const plan of plans(n))
      for (const stone of [0, 1] as const) {
        const w = shortest(plan, stone);
        const [own, other] = [column(plan, stone), column(plan, stone ? 0 : 1)];
        const d = freedom(plan);
        if (d) {
          assert.ok(d.some((x) => x));
          assert.deepEqual([dot(d, own), dot(d, other)].map(Math.abs), [0, 0]);
        }
        if (!w) {
          // One gram more here can be hidden by the other stone, or the stone was never on the balance.
          assert.ok(own.every((x) => !x) || together(plan));
          continue;
        }
        assert.deepEqual([dot(w.num, own), Math.abs(dot(w.num, other))], [w.den, 0]);
        near(square(w).n / square(w).d, dot(w.num, w.num) / w.den ** 2);
        if (d) {
          assert.equal(Math.abs(dot(w.num, d)), 0);
          const far = walked(w, d, 2);
          near(dot(far.num, own) / far.den, 1);
          assert.ok(dot(far.num, far.num) / far.den ** 2 > dot(w.num, w.num) / w.den ** 2);
        }
      }
});

test("five points: the numbers of the reading, and the sum of squares from its definition", () => {
  for (const [i, p] of Q.entries()) for (const q of Q.slice(0, i)) near(PLACES.reduce((s, x) => s + p(x) * q(x), 0), 0);
  const y = [1, 3, 2, 5, 4];
  near(slope(y), 0.8);
  near(height(y, 1, 3), 5.4);
  near(height(y, 4, 3), -24, 1e-6);
  [10, 3.6, 3.6 - 2 / 7, 3.6 - 2 / 7 - 0.1, 0].forEach((r, k) => near(rest(y, k), r));
  for (const h of [y, [0, 6, 1, 1, 2.5], [3, 3, 3, 3, 3]]) for (let k = 0; k <= 4; k++) near(rest(h, k), PLACES.reduce((s, x, i) => s + (h[i] - height(h, k, x)) ** 2, 0));
  near(compare(y, 1)!.F, 16 / 3);
  near(compare(y, 1)!.chance, 0.104, 1e-3);
  assert.equal(asFar(y), 16);
  assert.equal(asFar([3, 3, 3, 3, 3]), 120);
  assert.equal(compare([1, 2, 3, 4, 5], 1), null);
});

test("the laws of F agree with an integral over their densities", () => {
  const tail = (m: number, k: number, f: number) => {
    // F = (B/m)/((1−B)/k) with B from the Beta law; the ends are taken out by B = sin²u.
    const g = (u: number) => Math.sin(u) ** (m - 1) * Math.cos(u) ** (k - 1);
    const integral = (a: number, b: number) => Array.from({ length: 4000 }, (_, i) => g(a + ((i + 0.5) * (b - a)) / 4000)).reduce((s, x) => s + x, 0) * ((b - a) / 4000);
    const u = Math.asin(Math.sqrt((m * f) / (m * f + k)));
    return integral(u, Math.PI / 2) / integral(0, Math.PI / 2);
  };
  for (const y of [[1, 3, 2, 5, 4], [4, 0, 1, 2, 6], [2, 2.5, 6, 0, 1]])
    for (const d of [1, 2, 3] as const) {
      const c = compare(y, d)!;
      near(c.chance, tail(d, 4 - d, c.F), 1e-5);
    }
  near(beyond3(3.182), 0.05, 1e-4);
});

test("places for a line", () => {
  near(spread([-1, -1, 1, 1]).S, 4);
  assert.equal(spread([0.3, 0.3, 0.3, 0.3]).S, 0);
  near(spread([-2, -1, 0, 1, 2]).above(3), 1.1);
});

test("the table of boxes: rows are tests, columns are lists", () => {
  assert.equal(last(30), 61);
  assert.equal(last(4), 6);
  for (let N = 4; N <= 130; N++) {
    for (let m = 4; m <= N; m++) assert.equal(kept(m, N), N <= last(m));
    assert.ok(promise(N) >= 0.95);
  }
  assert.equal(first(6), 4);
  assert.equal(first(7), 5);
});

test("the purse: for every price the best basket, and the first pieces are always best", () => {
  for (const b of BASKETS) {
    assert.ok(BASKETS.every((c) => price(c) > price(b) || worth(c) <= worth(better(b))));
    if (steepest(b)) assert.equal(worth(better(b)), worth(b));
    else if (worth(better(b)) === worth(b)) {
      // With a coin the same price buys more: the steepest pieces first, and a part of the next one.
      let [left, power] = [price(b), 0];
      for (const r of READINGS) {
        const part = Math.min(1, left / r.price);
        [left, power] = [left - part * r.price, power + part * r.worth];
      }
      assert.ok(power > worth(b) + 1e-9);
    }
  }
  near(pValue(100, 59), 0.0886, 1e-4);
  near(pValue(100, 50), 1);
  near(Math.exp(logFortune(100, 59, 0.6)), 1.2 ** 59 * 0.8 ** 41, 1e-6);
  assert.equal(logFortune(300, 170, 0.5), 0);
});

test("hills: the slope of A is the mean, and the top is where the mean is the average", () => {
  for (const law of LAWS)
    for (const m of [0.2, 0.7, 0.9]) {
      const e = law.eta(m);
      near(law.mean(e), m);
      near((law.A(e + 1e-5) - law.A(e - 1e-5)) / 2e-5, m, 1e-6);
      for (const d of [-0.01, 0.01]) assert.ok(hill(law, m, e + d) < hill(law, m, e));
    }
  assert.equal(top(LAWS[0], 1), null);
  assert.equal(top(LAWS[0], 0), null);
  assert.equal(top(LAWS[1], 0), null);
});

test("curves for passed and failed: a best one exactly if nothing separates, compared with many curves", () => {
  const four = (r: string, h = [1, 2, 3, 4]): Pupil[] => h.map((hours, i) => ({ hours, passed: r[i] === "p" }));
  const swapped = answer(four("fpfp"));
  assert.ok(swapped.kind === "best");
  near(swapped.b, 0.91, 0.005);
  near(sigma(swapped.a + swapped.b), 0.2, 0.005);
  for (const h of [[1, 2, 3, 4], [1, 2, 2, 3], [2, 2, 2, 2], [0, 5, 5, 8]])
    for (let bits = 0; bits < 16; bits++) {
      const all = four([0, 1, 2, 3].map((i) => ((bits >> i) & 1 ? "p" : "f")).join(""), h);
      const got = answer(all);
      const z = all.map((p) => (p.passed ? [1, p.hours] : [-1, -p.hours]));
      const parted = Array.from({ length: 7200 }, (_, i) => [Math.cos((i * Math.PI) / 3600), Math.sin((i * Math.PI) / 3600)])
        .concat(h.flatMap((c) => [[-c, 1], [c, -1]]))
        .some(([a, b]) => z.every((v) => v[0] * a + v[1] * b >= -1e-12) && z.some((v) => v[0] * a + v[1] * b > 1e-9));
      assert.equal(got.kind !== "best", parted);
      if (got.kind === "best") for (const a of [-3, -1, 0, 1, 3]) for (const b of [-2, -0.5, 0, 0.5, 2]) assert.ok(logChance(all, a, b) <= logChance(all, got.a, got.b) + 1e-9);
      if (got.kind === "parted") {
        // Far out along the separating direction, with the best height at the border, the product comes near to `most` and stays below.
        const on = all.filter((p) => p.hours === got.at);
        const k = on.filter((p) => p.passed).length;
        const lift = on.length ? Math.log(k / (on.length - k)) : 0;
        const b = got.up ? 40 : -40;
        near(Math.exp(logChance(all, lift - b * got.at, b)), got.most, 1e-6);
      }
    }
});

test("the study of the reading, and one that no factor repairs", () => {
  assert.deepEqual(seen([100, 100, 1, 1]).map((x) => Math.round(x * 1e6) / 1e6), [60, 40, 30, 70]);
  near(quotient([100, 100, 1, 1])!, 3.5);
  near(quotient([50, 50, 3, 3])!, 3.5);
  near(quotient([100, 100, 2, 1])!, 1.75);
  assert.equal(quotient([100, 0, 1, 1]), null);
  assert.deepEqual([repaired([50, 50, 3, 3]), repaired([100, 50, 2, 1]), repaired([100, 100, 2, 1]), repaired([100, 100, 0, 1])], [true, true, false, false]);
});

test("weights of the boxes: the numbers of the reading", () => {
  const even = after(before("even", 30, 100), 30)!;
  near(listed(even, 30), 0.919, 5e-4);
  near(mean(even), 41, 0.05);
  const falling = after(before("falling", 30, 100), 30)!;
  near(listed(falling, 30), 0.958, 5e-4);
  near(mean(falling), 38.3, 0.05);
  near(mean(after(before("even", 30, 1000), 30)!), 43.5, 0.05);
  assert.equal(after(before("even", 30, 40), 41), null);
});

test("rules for four tickets: compared with all draws", () => {
  for (const N of [4, 5, 9, 12])
    for (const r of [{ u: 0, v: 2, w: -1 }, { u: 1.25, v: 0, w: -1 }, { u: 0.5, v: 1, w: 2 }, { u: 0, v: 0, w: 40 }]) {
      const draws: number[][] = [];
      for (let a = 1; a <= N; a++) for (let b = a + 1; b <= N; b++) for (let c = b + 1; c <= N; c++) for (let d = c + 1; d <= N; d++) draws.push([a, b, c, d]);
      const error = (q: typeof r) => draws.reduce((s, t) => s + (q.u * t[3] + (q.v * (t[0] + t[1] + t[2] + t[3])) / 4 + q.w - N) ** 2, 0) / draws.length;
      const j = judge(r, N);
      near(j.error, error(r), 1e-8);
      near(j.error - j.gone, error(averaged(r)), 1e-8);
      near(judge(averaged(r), N).error, error(averaged(r)), 1e-8);
    }
  near(judge({ u: 1.2, v: 0, w: -1 }, 40).error, 59.4, 0.05);
});

test("the staircase: the greatest distance is found among all places", () => {
  const some = [0.11, 0.52, 0.52, 0.6, 0.93];
  const far = farthest("even", some);
  let d = 0;
  for (let i = 0; i <= 100000; i++) d = Math.max(d, Math.abs(some.filter((x) => x <= i / 1e5).length / 5 - F("even", i / 1e5)));
  near(far.d, d, 1e-4);
  near(farthest("die", [6, 6, 6]).d, 5 / 6);
  assert.equal(farthest("die", [6, 6, 6]).at, 5);
});

test("the duel: the bound holds, and the coins of the reading", () => {
  near(rho(0.5, 0.8) ** 2, 0.9);
  for (const p of [0.05, 0.3, 0.5, 0.95])
    for (const q of [0.05, 0.4, 0.5, 0.8])
      for (const n of [1, 10, 55]) {
        near(heads(n, p, q).reduce((s, h) => s + h.chance, 0), 1);
        assert.ok(wrongWins(n, p, q) <= rho(p, q) ** n + 1e-9);
      }
  near(wrongWins(20, 0.4, 0.4), 1);
});

test("three numbers: the errors of the reading, and a sum that agrees with the formula of the theorem", () => {
  near(errors([0, 0, 0], 1).total, 2, 1e-6);
  near(errors([3, 0, 0], 1).each[0], 1.2, 0.05);
  for (const t of [[0, 0, 0], [3, 0, 0], [1, -2, 0.5]]) for (const a of [0, 0.7, 1, 2, 3]) near(errors(t, a).total, 3 - (2 * a - a * a) * errors(t, a).q, 1e-6);
  // A rough check of one coordinate by drawing from a fixed sequence.
  let [s, seed] = [0, 7];
  const u = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  const normal = () => Math.sqrt(-2 * Math.log(u())) * Math.cos(2 * Math.PI * u());
  for (let i = 0; i < 200000; i++) {
    const x = [3 + normal(), normal(), normal()];
    s += ((1 - 1 / dot(x, x)) * x[0] - 3) ** 2;
  }
  near(s / 200000, errors([3, 0, 0], 1).each[0], 0.02);
});
