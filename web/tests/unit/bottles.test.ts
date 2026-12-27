import assert from "node:assert/strict";
import { test } from "node:test";
import { fill, left, separate, WAYS, PAIRS } from "../../components/study/motion/bottle-case.ts";

const READERS = 4000;
const see = (seed: number, bottle: number, how: number) => separate(fill(seed), bottle, how, seed * 9 + bottle);
const products = (seed: number, how: number) => [0, 1, 2].map((b) => new Set(see(seed, b, how).map((s) => s.product)));

test("the numbers of products are those of the atom chem.shapes.third-change", () => {
  assert.deepEqual(PAIRS.map((p) => WAYS[p].filter((n) => n > 0).length), [2, 3, 1]);
  assert.ok(PAIRS.every((p) => WAYS[p].reduce((a, b) => a + b) === 4));
});

test("who concludes only from what was found is never wrong, who counts what is missing often is", () => {
  let forced = 0;
  let hasty = 0;
  for (let seed = 1; seed <= READERS; seed++) {
    const { holds } = fill(seed);
    const found = products(seed, 1);
    const ways = left(found);
    assert.ok(ways.some((w) => w.join() === holds.join()));
    if (ways.length === 1) forced++;
    if (found.some((f, i) => WAYS[holds[i]].filter((n) => n > 0).length !== f.size)) hasty++;
  }
  // The bench tells the reader: 38 of 100 wrong, 35 of 100 "not yet".
  assert.ok(Math.abs(hasty / READERS - 0.38) < 0.03, String(hasty / READERS));
  assert.ok(Math.abs(1 - forced / READERS - 0.35) < 0.03, String(forced / READERS));
});

test("three, two and one found are enough, and the largest share is always found", () => {
  assert.equal(left([new Set([0, 1, 2]), new Set([0, 1]), new Set([1])]).length, 1);
  assert.ok(left([new Set([0, 1]), new Set([0, 1]), new Set([1])]).length > 1);
  for (let seed = 1; seed <= READERS; seed++) for (const b of [0, 1, 2]) assert.ok(see(seed, b, 0).length > 0);
});
