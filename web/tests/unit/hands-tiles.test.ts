import assert from "node:assert/strict";
import test from "node:test";
import { length, pieces, serving, TIMES, tops, under } from "../../components/study/hands/ana-fourier/tiles.ts";

const flat = (n: number) => Array(TIMES).fill(n);
let seed = 5;
const random = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
const lines = Array.from({ length: 200 }, () => Array.from({ length: TIMES }, () => random(8)));

test("below a line every frequency lies in the lower half of exactly one tile that serves it", () => {
  for (const line of [...lines, flat(0), flat(7)])
    for (let x = 0; x < TIMES; x++)
      for (let n = 0; n < 8; n++) {
        const over = serving(line).filter((t) => t.at.includes(x) && n >= t.low && n < (t.low + t.high) / 2);
        assert.equal(over.length, n < line[x] ? 1 : 0);
      }
});

test("the lengths of the pieces add up to the number", () => {
  for (let n = 0; n < 8; n++) {
    assert.equal(pieces(n).reduce((a, b) => a + b, 0), n);
    assert.deepEqual(pieces(n), serving(flat(n)).filter((t) => t.at.includes(0)).map((t) => (t.high - t.low) / 2));
  }
});

test("two tiles share a cell if and only if one lies under the other", () => {
  for (const line of lines.slice(0, 40)) {
    const all = serving(line);
    for (const s of all)
      for (const u of all) {
        assert.equal(s.wide * (s.high - s.low), TIMES);
        const meet = s.from < u.from + u.wide && u.from < s.from + s.wide && s.low < u.high && u.low < s.high;
        assert.equal(meet, under(s, u) || under(u, s));
      }
  }
});

test("every tile lies under a top, no two tops meet, and a line at rest needs one round of them", () => {
  for (const line of lines) {
    const [all, top] = [serving(line), tops(serving(line))];
    assert.ok(all.every((s) => top.some((t) => under(s, t))));
    top.forEach((s, i) => top.slice(0, i).forEach((t) => assert.ok(!under(s, t) && !under(t, s))));
  }
  for (let n = 1; n < 8; n++) {
    const top = tops(serving(flat(n)));
    assert.equal(length(top), 1);
    assert.equal(new Set(top.map((t) => t.wide)).size, 1);
  }
  assert.equal(serving(flat(0)).length, 0);
});

test("tops with more than one round in all share a time, and then their frequencies are disjoint", () => {
  let seen = 0;
  for (const line of lines) {
    const top = tops(serving(line));
    if (length(top) <= 1) continue;
    seen++;
    assert.ok(top.some((s, i) => top.slice(0, i).some((t) => s.from < t.from + t.wide && t.from < s.from + s.wide && (s.high <= t.low || t.high <= s.low))));
  }
  assert.ok(seen > 0);
});
