import assert from "node:assert/strict";
import test from "node:test";
import { CURVES, TRADES, WALKS, around, blocked, crossings, letters, meaning, move, now, reduce, spell, strict, trade, why, type Law } from "../../components/study/hands/top-surgery/walks.ts";

const same = (v: number[], w: number[]) => v.length === w.length && (v.length === 0 || v.some((_, i) => [...v.slice(i), ...v.slice(0, i)].join() === w.join()));

test("the walks spell their laws and stay clear of the holes", () => {
  assert.deepEqual(WALKS.map((w) => spell(w.walk)), [[1, 2, -1, -2], [1, 1], [1], [1, -2]]);
  const laws: Record<Law, number[]> = { r: [1, 2, -1, -2, -2], s: [2, 1, -2, -1, -1], a: [1], b: [2], "1": [] };
  for (const l in laws) assert.deepEqual(spell(CURVES[l as Law]), laws[l as Law]);
  for (const w of [...WALKS.map((x) => x.walk), ...Object.values(CURVES)]) assert.equal(blocked(w), false);
});

test("small moves that touch no hole do not change the word, up to its beginning", () => {
  let seed = 7;
  const random = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (const { walk } of WALKS) {
    let w = walk;
    for (let k = 0; k < 3000; k++) {
      const i = Math.floor(random() * w.length);
      const next = move(w, i, w[i][0] + 6 * random() - 3, w[i][1] + 6 * random() - 3);
      if (blocked(next)) continue;
      w = next;
      assert.ok(same(around(spell(w)), around(spell(walk))));
    }
  }
});

test("letters cancel, also around the corner", () => {
  assert.deepEqual(reduce([1, 2, -2, 1, -1]), [1]);
  assert.deepEqual(around([1, 2, -1]), [2]);
  assert.equal(letters([1, 1, -2, -2, 1]), "_a_^{2}_b_^{−2}_a_");
  assert.equal(letters([]), "1");
  assert.match(meaning([1, 2, -2, -1]), /says nothing/);
  assert.match(meaning([2, -1, -2, 1]), /order does not matter/);
  assert.match(meaning([1, 2]), /inverse of the other/);
});

test("a triangle has no double point, a figure eight has one", () => {
  assert.equal(crossings([[0, 0], [10, 0], [0, 10]]).length, 0);
  assert.deepEqual(crossings([[0, 0], [10, 10], [10, 0], [0, 10]]), [{ at: [5, 5], over: 2 }]);
});

test("where a trade is refused, the largest abelian quotient of the others is infinite", () => {
  const rows: Record<Law, number[]> = { r: [0, 1], s: [1, 0], a: [1, 0], b: [0, 1], "1": [0, 0] };
  for (let k = 0; k < 16; k++) {
    const laws = (["r", "s", "a", "b"] as Law[]).filter((_, i) => (k >> i) & 1);
    const infinite = laws.every((l) => laws.every((m) => rows[l][0] * rows[m][1] === rows[l][1] * rows[m][0]));
    assert.equal(strict(laws), !infinite, laws.join());
    // A letter that is named as free lies outside the span of the laws.
    const named = why(laws).match(/No power _([ab])_/)?.[1];
    if (infinite) assert.ok(laws.every((l) => rows[l][named === "a" ? 0 : 1] === 0), laws.join());
    else assert.equal(named, undefined);
  }
});

test("both tangled laws can be traded away, but not at once", () => {
  const start = TRADES.map(() => false);
  assert.equal(trade(start, 0).allowed, false);
  assert.equal(trade(start, 1).allowed, false);
  const end = [2, 3, 0, 1].reduce((d, i) => trade(d, i).done, start);
  assert.deepEqual(now(end), ["1", "1", "a", "b"]);
});
