import assert from "node:assert/strict";
import { test } from "node:test";
import { names, swap, toggle, torn, type Pair, type Socks } from "../../components/study/hands/set-choice/swaps.ts";

const WAYS: Pair[] = [[false, false], [false, true], [true, false], [true, true]];
const all = (n: number): Pair[][] => (n ? all(n - 1).flatMap((r) => WAYS.map((w) => [...r, w])) : [[]]);

test("the pairs that need a name are the smallest set such that every swap outside of it keeps the set", () => {
  for (const pairs of all(4)) {
    const same = (d: number[]) => {
      // Every swap of any of the pairs outside d, several at once included.
      const free = [0, 1, 2, 3].filter((i) => !d.includes(i));
      return Array.from({ length: 1 << free.length }, (_, m) => free.filter((_, k) => (m >> k) & 1)).every((s) => `${s.reduce(swap, pairs as readonly Pair[])}` === `${pairs}`);
    };
    const enough = Array.from({ length: 16 }, (_, m) => [0, 1, 2, 3].filter((i) => (m >> i) & 1)).filter(same);
    const need = torn(pairs);
    assert.ok(same(need));
    assert.ok(enough.every((d) => need.every((i) => d.includes(i))));
  }
});

test("one sock from every further pair cannot be named, and a second touch undoes the first", () => {
  const pairs = all(2)[6];
  const socks: Socks = { pairs, rest: "one" };
  assert.equal(names(socks), null);
  assert.deepEqual(names({ ...socks, rest: "both" }), torn(pairs));
  assert.deepEqual(toggle(toggle(pairs, 1, 0), 1, 0), pairs);
  assert.deepEqual(swap(swap(pairs, 0), 0), pairs);
});
