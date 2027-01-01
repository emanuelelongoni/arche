import assert from "node:assert/strict";
import test from "node:test";
import { D4, Q8, S3, V4, gcd, order, residues, size, subgroups, units, upTo } from "../../components/study/hands/grp-foundations/groups.ts";
import { allowed, fibres, fits, nearest, part, respected } from "../../components/study/hands/grp-homs/maps.ts";
import { holds, law } from "../../components/study/hands/grp-order/law.ts";
import { FULL, chain, closure, completed, covers, hull, rules, within, type Point } from "../../components/study/hands/grp-order/sets.ts";

const from1 = (n: number) => upTo(n).map((i) => i + 1);

test("homomorphisms between dials: which there are, their fibres, and there and back", () => {
  for (const m of from1(18)) for (const n of from1(18)) {
    const list = allowed(m, n);
    assert.equal(list.length, gcd(m, n));
    for (const s of upTo(n)) {
      const good = upTo(3 * m).every((x) => (s * x) % n === (s * (x % m)) % n);
      assert.equal(fits(m, n, s), good);
      assert.equal(nearest(m, n, s), Math.max(...list.filter((t) => t <= s)));
    }
    for (const s of list) {
      const all = fibres(m, n, s);
      const K = all[0].from;
      assert.equal(K.length * all.length, m);
      for (const f of all) assert.deepEqual([...f.from].sort((x, y) => x - y), K.map((k) => (k + f.from[0]) % m).sort((x, y) => x - y));
    }
  }
  assert.deepEqual(part(12, 4), [0, 3, 6, 9]);
  assert.deepEqual([[0, 1, 3, 2], [0, 1, 2, 3]].map((f) => respected(residues(4), units(5), f).length === 16), [true, false]);
});

test("the law for intersection and join holds for all subgroups exactly in the cyclic groups", () => {
  for (const g of [V4, S3, D4, Q8, ...from1(24).map(residues), ...from1(24).map(units)]) {
    const { good, all } = law(g);
    assert.equal(good === all, upTo(size(g)).some((a) => order(g, a) === size(g)), g.name);
  }
  assert.ok(!holds(V4, [0, 3], [0, 1], [0, 2]));
});

test("families of closed sets: all 256 of them", () => {
  for (const f of upTo(256)) {
    const family = upTo(8).filter((a) => f & (1 << a));
    const closed = family.includes(FULL) && family.every((a) => family.every((b) => family.includes(a & b)));
    assert.equal(upTo(8).every((a) => closure(family, a) !== undefined), closed);
    const all = completed(family);
    assert.ok(upTo(8).every((a) => closure(all, a) !== undefined));
    if (!closed) continue;
    assert.deepEqual(all, family);
    const keys = rules(family);
    assert.deepEqual(upTo(8).filter((a) => keys.every(({ from, x }) => !within(from, a) || a & (1 << x))), family);
    // Closing respects unions exactly if unions of two closed sets are closed.
    assert.equal(upTo(8).every((a) => upTo(8).every((b) => closure(family, a | b) === (closure(family, a)! | closure(family, b)!))), family.every((a) => family.every((b) => family.includes(a | b))));
  }
});

test("the band around nails, and chains of steps", () => {
  const square: Point[] = [[0, 0], [2, 0], [2, 2], [0, 2], [1, 1], [1, 0]];
  assert.equal(hull(square).length, 4);
  assert.ok(covers(hull(square), [1, 2]) && !covers(hull(square), [3, 1]));
  assert.ok(covers(hull([[0, 0], [4, 2]]), [2, 1]) && !covers(hull([[0, 0], [4, 2]]), [6, 3]) && !covers(hull([[0, 0], [4, 2]]), [2, 2]));
  assert.ok(covers(hull([[0, 0], [1, 1], [3, 3]]), [2, 2]) && !covers(hull([[0, 0], [1, 1], [3, 3]]), [2, 1]) && !covers([], [0, 0]));
  for (const n of from1(16)) for (const a of upTo(n)) for (const b of upTo(n)) for (const y of upTo(n)) {
    const way = chain(n, a, b, 0, y);
    assert.equal(way !== null, y % [a, b].reduce(gcd, n) === 0);
    let at = 0;
    for (const s of way ?? []) {
      assert.ok([a, b][s.by] === (s.to - at + n) % n || [a, b][s.by] === (at - s.to + n) % n);
      at = s.to;
    }
  }
});
