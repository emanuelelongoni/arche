import assert from "node:assert/strict";
import { test } from "node:test";
import { can, move, RULES, START, total } from "../../components/study/hands/prob-independence/corners.ts";
import { count } from "../../components/study/hands/prob-independence/events.ts";
import { clash, list } from "../../components/study/hands/prob-independence/primes.ts";
import { rows, yes } from "../../components/study/hands/prob-independence/questions.ts";
import { fortune, LAST, sums, when } from "../../components/study/hands/prob-independence/rule.ts";

test("on a die with a prime number of sides only sure events are independent", () => {
  const event = (n: number, m: number) => Array.from({ length: n }, (_, i) => Boolean(m & (1 << i)));
  for (const n of [2, 3, 5, 7]) for (let a = 0; a < 2 ** n; a++) for (let b = 0; b < 2 ** n; b++) {
    const c = count(event(n, a), event(n, b));
    assert.equal(c.free, c.sure);
  }
  assert.ok(count([false, true, false, true, false, true], [false, false, true, false, false, true]).free);
});

test("moves round four corners keep the sums of rows and columns, and the average of X + Y", () => {
  let t = START;
  for (const [p, q] of [[[0, 0], [1, 1]], [[0, 0], [2, 2]], [[1, 0], [0, 1]]]) {
    assert.ok(can(t, p, q));
    t = move(t, p, q);
    assert.deepEqual(t.map((r) => r.reduce((a, b) => a + b)), [6, 6, 6]);
    assert.deepEqual([0, 1, 2].map((x) => t.reduce((a, r) => a + r[x], 0)), [6, 6, 6]);
    assert.equal(total(t, RULES[0].g), total(START, RULES[0].g));
  }
  assert.ok(!can(t, [0, 0], [0, 1]) && !can(t, [0, 0], [1, 0]));
  assert.equal(total(move(START, [0, 0], [1, 1]), RULES[1].g) - total(START, RULES[1].g), -1);
});

test("questions about three coins", () => {
  for (let i = 1; i < 8; i++) for (let j = 1; j < i; j++) assert.equal(rows([i, j], 3).seen, 4);
  assert.deepEqual(rows([1, 2, 4], 3), { seen: 8, all: 8, missing: null });
  const lamp = rows([1, 2, 3], 3);
  assert.equal(lamp.seen, 4);
  assert.ok(![0, 1, 2, 3, 4, 5, 6, 7].some((t) => [1, 2, 3].every((s, i) => yes(s, t) === lamp.missing![i])));
  for (let m = 0; m < 128; m++) {
    const sets = [1, 2, 3, 4, 5, 6, 7].filter((_, i) => m & (1 << i));
    if (sets.length > 3) assert.ok(rows(sets, 3).seen < 2 ** sets.length);
  }
});

test("lists of numbers and the primes 2 and q", () => {
  for (let N = 1; N <= 60; N++) for (const q of [3, 5, 7]) {
    const n = Array.from({ length: N }, (_, i) => i + 1);
    const c = list(N, q);
    assert.deepEqual([c.a, c.b, c.both], [2, q, 2 * q].map((d) => n.filter((x) => x % d === 0).length));
    if (N % (2 * q) === 0) assert.ok(c.free);
  }
  assert.ok(list(8, 3).free && !list(9, 3).free);
  for (let N = 3; N <= 60; N++) assert.ok(clash(N).length > 0);
});

test("no rule changes the average, and going home when ahead is often a win", () => {
  const words = [""];
  for (const w of words) if (w.length < LAST - 1) words.push(w + "T", w + "H");
  assert.equal(words.length, 15);
  for (let k = 0; k < 2 ** 15; k += 7) assert.equal(sums(when((w) => Boolean(k & (1 << words.indexOf(w))))).win, 0);
  const s = sums(when((w) => fortune(w) > 0));
  assert.deepEqual(s, { win: 0, tosses: 38, ahead: 10 }); // 1 + 1/2 + 1/2 + 3/8 tosses
});
