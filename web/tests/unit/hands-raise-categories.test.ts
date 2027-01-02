import assert from "node:assert/strict";
import test from "node:test";
import { DARK, GAME, TRIPLES, changed, failing, press, quiz } from "../../components/study/hands/cat-products/lamps.ts";

const lists = (n: number, m: number): number[][] => (n ? lists(n - 1, m).flatMap((f) => Array.from({ length: m }, (_, y) => [...f, y])) : [[]]);

test("no lamp with two states serves the quiz, and with more states the verdict is the definition", () => {
  const works = [2, 3, 4].map((n) => {
    let count = 0;
    for (const r of lists(n, n)) for (const b of lists(n, n)) {
      const firstWins = [r, b].every((f) => [r, b].every((g) => f.every((y) => g[y] === y)));
      const verdict = quiz([r, b]);
      assert.equal(verdict === null, firstWins && r.join() !== b.join());
      assert.equal(verdict === "same", firstWins && r.join() === b.join());
      if (verdict && verdict !== "same") assert.notEqual([r, b][verdict.g][[r, b][verdict.f][verdict.x]], [r, b][verdict.f][verdict.x]);
      count += +(verdict === null);
    }
    return count;
  });
  assert.equal(works[0], 0);
  assert.ok(works[1] > 0 && works[2] > 0);
});

test("a rule for three buttons is carried out by its lamp exactly if all 27 triples agree", () => {
  let good = 0;
  let nearest = 9;
  for (const rule of lists(9, 3)) {
    const obeys = TRIPLES.every(([f, g]) => [0, 1, 2, DARK].every((u) => press(rule, g, press(rule, f, u)) === press(rule, rule[3 * g + f], u)));
    assert.equal(failing(rule).length === 0, obeys);
    if (!obeys) continue;
    good++;
    nearest = Math.min(nearest, changed(rule));
  }
  assert.deepEqual([good, nearest, failing(GAME).length], [113, 2, 6]);
});
