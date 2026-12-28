import assert from "node:assert/strict";
import test from "node:test";
import { ARRANGEMENTS, GIVEN, changed, losers, others, short, turns, type Person, type Plan } from "../../components/study/hands/grp-permutations/open-game.ts";

const persons = (p: number): Person[] =>
  [1, 2, 3].flatMap((first) => {
    const [x, y] = others(p);
    const boxes = others(first);
    return boxes.flatMap((a) => boxes.map((b) => ({ first, then: { [x]: a, [y]: b } })));
  });
const PLANS: Plan[] = persons(1).flatMap((a) => persons(2).flatMap((b) => persons(3).map((c) => [a, b, c])));
const wins = (plan: Plan) => ARRANGEMENTS.filter((s) => !losers(plan, s).length).length;

test("every plan for three people wins the open game four times out of six, and each row appears once", () => {
  assert.equal(PLANS.length, 1728);
  for (const plan of PLANS) {
    const rows = ARRANGEMENTS.map((s) => turns(plan, s));
    assert.equal(new Set(rows.map((r) => r.flat().join())).size, 6);
    assert.equal(rows.filter(short).length, 4);
    // Each turn ends with the smallest number that was missing.
    for (const r of rows) r.forEach((t, i) => assert.equal(t.at(-1), Math.min(...r.slice(i).flat())));
    // Whoever wins with closed boxes wins with open ones.
    ARRANGEMENTS.forEach((s, i) => losers(plan, s).length || assert.ok(short(rows[i])));
  }
});

test("six of the plans win four times with closed boxes, and no plan more often", () => {
  const all = PLANS.map(wins);
  assert.equal(Math.max(...all), 4);
  assert.equal(all.filter((n) => n === 4).length, 6);
  assert.deepEqual(GIVEN.map((g) => wins(g.plan)), [0, 2, 4]);
});

test("a changed plan never names the same box twice", () => {
  for (const { plan } of GIVEN)
    for (const p of [1, 2, 3])
      for (const box of [1, 2, 3]) {
        const x = changed(plan, p, null, box)[p - 1];
        assert.equal(x.first, box);
        for (const q of others(p)) assert.ok(x.then[q] !== box && [1, 2, 3].includes(x.then[q]));
      }
});
