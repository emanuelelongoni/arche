import assert from "node:assert/strict";
import test from "node:test";
import { after, all, asList, back, cycles, newList, type Motion } from "../../components/study/hands/grp-portrait/motions.ts";
import { EIGHT, say, times, twoWays } from "../../components/study/hands/grp-portrait/quaternion.ts";

const orders = (l: number[]): number[][] => (l.length ? l.flatMap((a) => orders(l.filter((b) => b !== a)).map((r) => [a, ...r])) : [[]]);
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

test("the motions of a polygon multiply as their lists do", () => {
  for (const n of [3, 4, 5, 8]) {
    assert.equal(all(n).length, 2 * n);
    for (const g of all(n)) {
      assert.deepEqual(asList(after(g, back(g, n), n), n), asList([1, 0], n));
      for (const h of all(n)) assert.deepEqual(asList(after(g, h, n), n), asList(h, n).map((x) => asList(g, n)[x]));
    }
  }
});

test("the renamings that keep the list are the maps x -> ax + b", () => {
  for (const n of [3, 4, 5, 6]) {
    const units = Array.from({ length: n }, (_, a) => a).filter((a) => gcd(a, n) === 1).length;
    const good = orders(Array.from({ length: n }, (_, i) => i)).filter((p) => newList(p).every((g) => g.kept));
    assert.equal(good.length, n * units);
  }
  assert.equal(cycles([1, 0, 3, 2]), "(0 1)(2 3)");
});

test("an eighth of a turn exchanges the two kinds of mirrors of the square, and sixteen motions give eight automorphisms", () => {
  const square: Motion[] = all(8).filter((g) => g[1] % 2 === 0);
  const t: Motion = [1, 1];
  assert.deepEqual(after(after(t, [-1, 0], 8), back(t, 8), 8), [-1, 2]);
  const autos = new Set(all(8).map((h) => square.map((g) => after(after(h, g, 8), back(h, 8), 8)).join(";")));
  assert.equal(autos.size, 8);
});

test("the eight elements of the quaternion group", () => {
  for (const x of EIGHT) for (const y of EIGHT) for (const z of EIGHT) assert.deepEqual(times(times(x, y), z), times(x, times(y, z)));
  assert.equal(say(times([1, 1], [1, 2])), "k");
  assert.equal(say(times([1, 2], [1, 1])), "−k");
  assert.equal(EIGHT.filter((q) => say(times(q, q)) === "1").length, 2);
});

test("b squared can only be e or the half turn", () => {
  for (let m = 3; m <= 12; m++) {
    const good = Array.from({ length: m }, (_, t) => t).filter((t) => twoWays(m, t)[0] === twoWays(m, t)[1]);
    assert.deepEqual(good, m % 2 ? [0] : [0, m / 2]);
  }
});
