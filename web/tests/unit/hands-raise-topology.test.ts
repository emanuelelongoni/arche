import assert from "node:assert/strict";
import test from "node:test";
import { POINTS, WORDS, closure, interior, more, name, orbit, outside, play, swap, type Fill, type Pieces } from "../../components/study/hands/top-nearness/pieces.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const fills: Fill[] = ["none", "all", "frac", "rest"];
const many: Pieces[] = [];
let seed = 11;
const next = (n: number) => (seed = (seed * 16807) % 2147483647) % n;
for (let i = 0; i < 3000; i++) many.push({ gaps: upTo(POINTS + 1).map(() => fills[next(4)]), points: upTo(POINTS).map(() => next(2) === 0) });

test("the outside: by its definition at each point, and the three laws that shorten a row", () => {
  for (const a of many) {
    const o = outside(a);
    // A number is outside if what lies next to it on both sides, and the number itself, have nothing of the set.
    o.points.forEach((p, i) => assert.equal(p, !a.points[i] && a.gaps[i] === "none" && a.gaps[i + 1] === "none"));
    o.gaps.forEach((g, i) => assert.equal(g, a.gaps[i] === "none" ? "all" : "none"));
    assert.equal(name(play("oso", a)), name(o));
    assert.equal(name(play("oooo", a)), name(play("oo", a)));
    assert.equal(name(play("os", a)), name(interior(a)));
    assert.equal(name(play("so", a)), name(closure(a)));
    // The third outside is the first exactly if it misses the set.
    const third = play("ooo", a);
    const meets = third.points.some((p, i) => p && a.points[i]) || third.gaps.some((g, i) => g === "all" && a.gaps[i] !== "none");
    assert.equal(name(third) === name(o), !meets);
    assert.equal(more(o, third) === "", name(third) === name(o));
  }
});

test("the seven rows and their swaps are all that closure and complement make", () => {
  let most = 0;
  for (const a of many) {
    const rows = new Set([...WORDS, ...WORDS.map((w) => `s${w}`)].map((w) => name(play(w, a))));
    assert.deepEqual([...rows].sort(), orbit(a).map(name).sort());
    most = Math.max(most, rows.size);
  }
  assert.equal(most, 14);
});

test("what one set has and another has not, in words", () => {
  const none = upTo(POINTS + 1).map((): Fill => "none");
  const a: Pieces = { gaps: none.map((g, i) => (i === 2 ? "frac" : g)), points: upTo(POINTS).map((i) => i === 1) };
  const empty: Pieces = { gaps: none, points: upTo(POINTS).map(() => false) };
  assert.equal(more(a, a), "");
  assert.equal(more(a, closure(a)), "2 and the numbers that are not fractions between 1 and 2");
  assert.equal(more(closure(a), a), "");
  assert.equal(more(empty, a), "1 and the fractions between 1 and 2");
  assert.ok(more(empty, outside(empty)).endsWith("and the numbers above 5"));
});
