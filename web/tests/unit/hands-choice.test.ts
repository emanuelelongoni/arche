import assert from "node:assert/strict";
import test from "node:test";
import { believed, enemy, forecasts, told } from "../../components/study/hands/choice/belief.ts";
import { climb, first } from "../../components/study/hands/choice/climbing.ts";
import { decide, direct, lane, levels, open, order, places } from "../../components/study/hands/choice/ordering.ts";
import { both, full, press, state } from "../../components/study/hands/choice/rails.ts";
import { has, leap, named, RULES, step, type Place } from "../../components/study/hands/choice/rows.ts";
import { leads, N, NUMBERS, residue } from "../../components/study/hands/choice/socks.ts";
import { counts, empty, fixed, rule, symmetries, type Votes } from "../../components/study/hands/choice/voting.ts";

const pairs = (n: number) => Array.from({ length: n }, (_, a) => a).flatMap((a) => Array.from({ length: a }, (_, b) => [a, b]));
const votes = (n: number, bits: number): Votes => pairs(n).reduce((w, [a, b], k) => ((bits >> k) & 1 ? ((w[a][b] = true), w) : ((w[b][a] = true), w)), empty(n));

test("the rule for four things names somebody who stays in place under all symmetries", () => {
  for (let bits = 0; bits < 64; bits++) {
    const w = votes(4, bits);
    assert.equal(counts(w).reduce((a, b) => a + b), 6);
    const { taken } = rule(w);
    assert.ok(taken >= 0 && fixed(w)[taken]);
  }
});

test("for three, five and six things some votes leave nobody in place, for four none", () => {
  for (const n of [3, 4, 5, 6]) {
    let free = false;
    for (let bits = 0; bits < 2 ** pairs(n).length && !free; bits++) free = !fixed(votes(n, bits)).includes(true);
    assert.equal(free, n !== 4, String(n));
  }
  assert.equal(symmetries(votes(3, 0b101)).length % 2, 1);
});

test("the climb through the eight subsets shows two sets with one number after at most four looks", () => {
  for (let k = 0; k < 3 ** 8; k++) {
    const name = Array.from({ length: 8 }, (_, i) => (Math.floor(k / 3 ** i) % 3) + 1);
    const way = climb(name);
    const [a, b] = [first(name, way), way[way.length - 1]];
    const bit = 1 << (name[b] - 1);
    assert.ok(way.length <= 4 && a !== b && (a & b) === a && name[a] === name[b] && b & bit && !(a & bit));
  }
});

test("whatever is decided, the five things come into one line", () => {
  const go = (o: ReturnType<typeof order>): void => {
    const left = open(o);
    o.forEach((r, a) => r.forEach((v, b) => assert.ok(!(v && o[b][a]))));
    if (!left.length) return assert.deepEqual([...levels(o)].sort(), [0, 1, 2, 3, 4]);
    for (const [a, b] of left) [decide(o, a, b), decide(o, b, a)].forEach(go);
  };
  go(order(5, [[1, 4], [2, 4], [2, 3]]));
});

test("an arrow passes no thing that stands between its ends", () => {
  const go = (o: ReturnType<typeof order>): void => {
    const [at, level] = [places(o), levels(o)];
    for (const [a, b] of direct(o)) {
      const h = lane(o, a, b);
      assert.ok(h >= 2 && h <= 208);
      at.forEach(([, y], i) => assert.ok(level[i] <= level[a] || level[i] >= level[b] || Math.abs(h - y) >= 33));
    }
    for (const [a, b] of open(o)) [decide(o, a, b), decide(o, b, a)].forEach(go);
  };
  go(order(5, [[1, 4], [2, 4], [1, 3]]));
});

test("a railway without round trips that joins everything has one chosen station in each town", () => {
  let rails = full([2, 1]);
  assert.deepEqual(state(rails), { round: 0, cut: -1, lost: -1 });
  rails = press(rails, 0, 1, 0);
  assert.deepEqual(state(rails), { round: -1, cut: -1, lost: -1 });
  assert.deepEqual(rails.map(both), [[0], [0]]);
  assert.equal(state(press(rails, 0, 1, 1)).lost, 0);
  assert.equal(state(press(rails, 1, 0, 1)).cut, 1);
});

test("each of the two sets comes first for some steps, and the first numbers are right", () => {
  for (const { x } of NUMBERS) {
    const all = Array.from({ length: N }, (_, k) => leads(x, k + 1));
    assert.ok(all.includes(true) && all.includes(false));
    for (let n = 1; n <= N; n++) {
      const r = residue(x, n);
      assert.ok(r > 0 && r < 1 / n && Math.abs((r - x) * n - Math.round((r - x) * n)) < 1e-9);
    }
  }
});

test("the forecaster believes what fits, and never goes back in the row", () => {
  assert.deepEqual(believed([], 4), [0, 0, 0, 0]);
  assert.deepEqual(believed([1], 4), [1, 1, 1, 1]);
  assert.deepEqual(believed([0, 1], 4), [0, 1, 0, 1]);
  for (let bits = 0; bits < 2 ** 10; bits++) {
    const truth = Array.from({ length: 10 }, (_, i) => (bits >> i) & 1);
    const all = forecasts(truth);
    const met = new Set<string>();
    all.forEach(({ belief, wrong }, t) => {
      assert.deepEqual(belief.slice(0, t), truth.slice(0, t));
      if (!wrong) return;
      assert.ok(!met.has(belief.join("")));
      met.add(belief.join(""));
    });
    all.slice(1).forEach(({ belief }, t) => assert.equal(all[t].wrong, belief.join("") !== all[t].belief.join("")));
  }
});

test("each of the three rules names for what has been collected what its words say", () => {
  const halved = (x: number): number => (x === 0 ? Infinity : x % 2 ? 0 : 1 + halved(x / 2));
  const rank = [() => 0, (x: number) => x % 2, halved];
  RULES.forEach((r, i) => {
    const walk: Place[] = [{ rows: 0, more: 0 }];
    for (let k = 0; k < 5; k++) walk.push(step(walk[walk.length - 1]), step(step(walk[walk.length - 1])), leap(walk[walk.length - 1]));
    if (i === 2) walk.push({ rows: Infinity, more: 0 }, { rows: Infinity, more: 1 });
    for (const at of walk.filter((p) => p.rows <= r.rows && (p.rows < r.rows || i === 2 || p.more === 0))) {
      const missing = Array.from({ length: 400 }, (_, x) => x).filter((x) => !has(r, at, x));
      const best = missing.sort((x, y) => (rank[i](x) === rank[i](y) ? x - y : rank[i](x) - rank[i](y)))[0] ?? 0;
      assert.deepEqual(named(r, at), { x: BigInt(best), known: !missing.length }, `${r.name} ${JSON.stringify(at)}`);
    }
  });
});

test("the third rule names exact numbers, also after many rows", () => {
  assert.equal(String(named(RULES[2], { rows: 60, more: 0 }).x), "1152921504606846976");
  assert.equal(named(RULES[2], { rows: 1100, more: 1 }).x, 3n * 2n ** 1100n);
});

test("the enemy is right about every moment, and the refuted beliefs never become shorter", () => {
  const lamp = enemy();
  assert.ok(forecasts(lamp).every((f) => f.wrong));
  const size = lamp.map((_, t) => told(lamp.slice(0, t))).map(({ begin, block }) => begin.length + block.length);
  size.slice(1).forEach((n, i) => assert.ok(n >= size[i]));
});

test("as long as one set leads, its share of the step doubles when the steps are halved", () => {
  for (const { x } of NUMBERS)
    for (let n = 1; n <= 20; n++) {
      const share = (m: number) => Math.min(residue(x, m) * m, 1 - residue(x, m) * m);
      if (leads(x, n) === leads(x, 2 * n)) assert.ok(Math.abs(share(2 * n) - 2 * share(n)) < 1e-9);
      else assert.ok(share(n) > 0.25);
    }
});
