import assert from "node:assert/strict";
import test from "node:test";
import { believed, forecasts } from "../../components/study/hands/choice/belief.ts";
import { climb, first } from "../../components/study/hands/choice/climbing.ts";
import { decide, levels, open, order } from "../../components/study/hands/choice/ordering.ts";
import { both, full, press, state } from "../../components/study/hands/choice/rails.ts";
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
