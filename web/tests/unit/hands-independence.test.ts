import assert from "node:assert/strict";
import { test } from "node:test";
import { can, move, RULES, START, total } from "../../components/study/hands/prob-independence/corners.ts";
import { count, partners } from "../../components/study/hands/prob-independence/events.ts";
import { sights } from "../../components/study/hands/prob-independence/host.ts";
import { early, made, room } from "../../components/study/hands/prob-independence/primes.ts";
import { rows, yes } from "../../components/study/hands/prob-independence/questions.ts";
import { agree, EMPTY, HEART, LAMP, second, TALL, tosses, WIDE } from "../../components/study/hands/prob-independence/sheets.ts";
import { fortune, LAST, sums, when } from "../../components/study/hands/prob-independence/rule.ts";

test("on a die with a prime number of sides only sure events are independent", () => {
  const event = (n: number, m: number) => Array.from({ length: n }, (_, i) => Boolean(m & (1 << i)));
  for (const n of [2, 3, 5, 7]) for (let a = 0; a < 2 ** n; a++) for (let b = 0; b < 2 ** n; b++) {
    const c = count(event(n, a), event(n, b));
    assert.equal(c.free, c.sure);
  }
  assert.ok(count([false, true, false, true, false, true], [false, false, true, false, false, true]).free);
});

test("the number of events that are independent of A", () => {
  const event = (n: number, m: number) => Array.from({ length: n }, (_, i) => Boolean(m & (1 << i)));
  for (let n = 2; n <= 9; n++) for (let A = 0; A <= n; A++) {
    let k = 0;
    for (let b = 0; b < 2 ** n; b++) if (count(event(n, 2 ** A - 1), event(n, b)).free) k++;
    assert.equal(partners(A, n), k);
  }
  assert.equal(partners(3, 6), 20);
});

test("whatever the host does, the average of the first door is one third", () => {
  for (let a = 0; a <= 10; a++) for (let b = 0; b <= 10; b++) for (let c = 0; c <= 10; c++) {
    const s = sights([a, b, c]);
    assert.equal(s.reduce((x, r) => x + r.chance, 0), 30);
    assert.equal(s.reduce((x, r) => x + r.yours, 0), 10);
    for (const r of s) assert.ok(0 <= r.yours && r.yours <= r.chance);
  }
});

test("the largest average of X · Y has all grains on the diagonal", () => {
  const top = [[[0, 1], [1, 0]], [[0, 2], [2, 0]], [[1, 2], [2, 1]]].reduce((t, [p, q]) => move(move(t, p, q), p, q), START);
  assert.deepEqual(top, [[6, 0, 0], [0, 6, 0], [0, 0, 6]]);
  assert.equal(total(top, RULES[1].g), 84);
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

test("the room for the chance of 3 shrinks round 3 to the minus s", () => {
  assert.deepEqual(made(12).map((p) => p.n), [1, 2, 3, 4, 6, 8, 9, 12]);
  for (const s of [1.2, 2, 3]) {
    let width = Infinity;
    for (const N of [10, 1000, 1000000]) {
      const points = made(N);
      const [least, most] = room(points, 2 ** -s);
      assert.ok(least < 3 ** -s && 3 ** -s < most && most - least < width);
      width = most - least;
      assert.deepEqual(early(points, 2 ** -s, 3 ** -s), []);
      assert.ok(early(points, 2 ** -s, least * 0.999).length && early(points, 2 ** -s, most * 1.001).length);
      assert.ok(!early(points, 2 ** -s, least * 1.0001).length && !early(points, 2 ** -s, most * 0.9999).length);
    }
  }
  assert.deepEqual(early(made(10), 0.25, 0.2), [{ n: 9, than: 8 }]);
});

test("two sheets of tosses agree where the picture is light", () => {
  for (const picture of [LAMP, HEART, EMPTY]) {
    assert.equal(picture.length, WIDE * TALL);
    for (const seed of [1, 2, 3]) assert.deepEqual(agree(tosses(seed), second(tosses(seed), picture)), picture);
  }
  for (let seed = 1; seed < 20; seed++) for (const sheet of [tosses(seed), second(tosses(seed), LAMP)]) assert.ok(Math.abs(sheet.filter(Boolean).length - 144.5) < 40);
});

test("no rule changes the average, and going home when ahead is often a win", () => {
  const words = [""];
  for (const w of words) if (w.length < LAST - 1) words.push(w + "T", w + "H");
  assert.equal(words.length, 15);
  for (let k = 0; k < 2 ** 15; k += 7) assert.equal(sums(when((w) => Boolean(k & (1 << words.indexOf(w))))).win, 0);
  const s = sums(when((w) => fortune(w) > 0));
  assert.deepEqual(s, { win: 0, tosses: 38, ahead: 10, won: 10, lost: 10 }); // 1 + 1/2 + 1/2 + 3/8 tosses
});
