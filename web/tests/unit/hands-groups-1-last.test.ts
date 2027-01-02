import assert from "node:assert/strict";
import { test } from "node:test";
import { order, size, units, upTo } from "../../components/study/hands/grp-foundations/groups.ts";
import { factored, lcm } from "../../components/study/hands/grp-foundations/integers.ts";
import { allowed, begun, left, squares } from "../../components/study/hands/grp-foundations/squares.ts";
import { isGroup } from "../../components/study/hands/grp-foundations/tables.ts";
import { digits, exponent, powers } from "../../components/study/hands/grp-homs/near-one.ts";

test("tables with an identity: how many there are, and how many belong to groups", () => {
  // The numbers of reduced Latin squares, and for n symbols (n − 1)! / |Aut G| tables for each group G.
  assert.deepEqual([1, 2, 3, 4, 5, 6].map((n) => squares(n).length), [1, 1, 1, 4, 56, 9408]);
  assert.deepEqual([1, 2, 3, 4, 5, 6].map((n) => squares(n).filter((s) => s.group).length), [1, 1, 1, 4, 6, 80]);
  for (const { t, group } of squares(5)) {
    assert.equal(group, isGroup(t));
    for (const line of [...t, ...upTo(5).map((j) => t.map((r) => r[j]))]) assert.deepEqual([...line].sort(), upTo(5));
    // Every place of a full table allows only what stands there.
    assert.ok(t.every((r, i) => r.every((v, j) => String(allowed(t, i, j)) === String(v))));
  }
});

test("what is left when some places are filled in", () => {
  const t = begun(4);
  t[1][1] = 2;
  const one = left(t);
  assert.deepEqual([one.all.length, one.groups], [1, 1]);
  assert.deepEqual(one.common[1], [-1, -1, 3, 0]);
  const five = begun(5);
  five[1][1] = 0;
  assert.ok(left(five).all.length > 0);
  assert.equal(left(five).groups, 0);
});

test("near 1: each p-th power adds one factor p, for p = 2 from j = 2 on", () => {
  for (const p of [2, 3, 5, 7]) for (let x = 2; x <= 100; x++) {
    const all = powers(x, p, p > 5 ? 3 : 4);
    all.forEach(({ y, j, k }) => {
      assert.equal(y, BigInt(x) ** BigInt(p ** k));
      assert.equal(j, exponent(y - 1n, p));
      // The digits that are marked: zeros and the last 1.
      if (j) assert.deepEqual(digits(y, p, 10).slice(10 - j), [...upTo(j - 1).map(() => 0), 1]);
      assert.ok(j! < 10);
    });
    if (all[0].j && (p > 2 || all[0].j > 1)) assert.deepEqual(all.map((r) => r.j), all.map((_, k) => all[0].j! + k));
    if (!all[0].j) assert.ok(all.every(({ y }) => Number(y % BigInt(p)) === x % p));
  }
});

test("a unit in the parts of the modulus: the orders have the order as least common multiple, and the list of the theorem", () => {
  for (let n = 1; n <= 36; n++) {
    const G = units(n);
    const parts = factored(n).map(([p, k]) => p ** k);
    const orders = G.names.map((_, x) => order(G, x));
    G.names.forEach((u, x) => assert.equal(orders[x], parts.map((q) => order(units(q), units(q).names.indexOf(String(+u % q)))).reduce(lcm, 1)));
    const odd = factored(n).filter(([p]) => p > 2).length;
    const twos = factored(n).find(([p]) => p === 2)?.[1] ?? 0;
    const cyclic = orders.includes(size(G));
    assert.equal(cyclic, (odd === 0 && twos <= 2) || (odd === 1 && twos <= 1));
    assert.equal(cyclic, upTo(size(G)).filter((x) => G.times(x, x) === 0).length <= 2);
  }
});
