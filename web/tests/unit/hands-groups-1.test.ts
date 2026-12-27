import assert from "node:assert/strict";
import test from "node:test";
import { factors, move, nodes, subtract, ways, written, type Tree } from "../../components/study/hands/grp-foundations/brackets.ts";
import { D4, Q8, S3, V4, abelian, commute, gcd, generated, inverse, leaves, mod, order, power, residues, size, subgroups, units, upTo } from "../../components/study/hands/grp-foundations/groups.ts";
import { factorial, linked, reached, type Swap } from "../../components/study/hands/grp-foundations/shelf.ts";
import { after, back, differ, merged, undoable } from "../../components/study/hands/grp-foundations/steps.ts";
import { bracketsMatter, cannotCancel, halves, isGroup, type Table } from "../../components/study/hands/grp-foundations/tables.ts";
import { laid, parts } from "../../components/study/hands/grp-foundations/walks.ts";

const SMALL = [S3, V4, D4, Q8, ...upTo(12).map((n) => residues(n + 1)), ...upTo(16).map((n) => units(n + 1))];
const lists = (n: number, m: number): number[][] => (n ? lists(n - 1, m).flatMap((f) => upTo(m).map((y) => [...f, y])) : [[]]);

test("each small group is a group, and its powers, inverses and orders are right", () => {
  for (const g of SMALL) {
    const all = upTo(size(g));
    for (const a of all) {
      assert.deepEqual([g.times(a, 0), g.times(0, a), g.times(a, inverse(g, a)), g.times(inverse(g, a), a)], [a, a, 0, 0], g.name);
      for (const b of all) for (const c of all) assert.equal(g.times(g.times(a, b), c), g.times(a, g.times(b, c)), g.name);
      const n = order(g, a);
      assert.equal(size(g) % n, 0);
      for (let k = -9; k < 14; k++) {
        assert.equal(g.times(power(g, a, k), a), power(g, a, k + 1));
        assert.equal(power(g, a, k) === 0, k % n === 0);
      }
    }
  }
  assert.deepEqual([S3, V4, D4, Q8].map((g) => upTo(size(g)).filter((a) => order(g, a) === 2).length), [3, 3, 5, 1]);
  assert.deepEqual([S3, V4, D4, Q8].map(abelian), [false, true, false, false]);
  const at = (n: string) => D4.names.indexOf(n);
  assert.equal(D4.times(at("s"), at("r")), at("r³s"));
  assert.equal(S3.times(S3.names.indexOf("(1 2)"), S3.names.indexOf("(1 3)")), S3.names.indexOf("(1 3 2)"));
  for (let n = 1; n < 30; n++) for (let k = 0; k <= n; k++) assert.equal(order(residues(n), k % n), n / gcd(n, k));
});

test("all subgroups: the list agrees with a look at every subset, and so do the tests", () => {
  for (const g of [S3, V4, D4, Q8, residues(12), residues(1)]) {
    const found = new Set(subgroups(g).map(String));
    const n = size(g);
    for (let s = 0; s < 2 ** n; s++) {
      const set = upTo(n).filter((x) => (s >> x) & 1);
      const by = set.length > 0 && set.every((a) => set.includes(inverse(g, a)) && set.every((b) => set.includes(g.times(a, b))));
      assert.equal(found.has(String(set)), by);
      assert.equal(set.length > 0 && !leaves(g, set, "ab⁻¹"), by);
      assert.equal(set.length > 0 && !leaves(g, set, "ab"), by);
    }
    assert.deepEqual(generated(g, []), [0]);
  }
  assert.deepEqual([S3, V4, D4, Q8, residues(12)].map((g) => subgroups(g).length), [6, 5, 10, 6, 6]);
});

test("two steps: undone in the other order, and what merges cannot be undone", () => {
  for (let n = 0; n <= 3; n++) for (const f of lists(n, n)) for (const g of lists(n, n)) {
    assert.equal(undoable(f), !merged(f));
    assert.equal(undoable(after(f, g)), undoable(f) && undoable(g));
    if (!undoable(f) || !undoable(g)) continue;
    assert.deepEqual(back(after(f, g)), after(back(g), back(f)));
    assert.equal(differ(after(back(f), back(g)), back(after(f, g))) < 0, differ(after(f, g), after(g, f)) < 0);
  }
});

test("brackets: all ways, each move keeps a product and changes a difference, and it ends at the left", () => {
  assert.deepEqual([1, 2, 3, 4, 5, 6].map((n) => ways(n).length), [1, 1, 2, 5, 14, 42]);
  const letters = (i: number) => "abcdef"[i];
  assert.equal(written(ways(4)[0], letters), "((ab)c)d");
  const strings = (t: Tree): string => (typeof t === "number" ? letters(t) : strings(t[0]) + strings(t[1]));
  const v = [40, 19, 11, 6, 3, 1];
  for (let n = 2; n <= 6; n++) for (const t of ways(n)) {
    const open = nodes(t).filter((x) => x.open);
    assert.equal(nodes(t).length, n - 1);
    assert.equal(open.length === 0, written(t, letters) === written(ways(n)[0], letters));
    for (let at = 0; at < n - 1; at++) assert.equal(!!move(t, at), open.some((x) => x.at === at));
    for (const { at } of open) {
      const m = move(t, at)!;
      assert.equal(factors(m.tree), n);
      assert.equal(strings(m.tree), strings(t));
      assert.ok(written(t, letters).includes(written([m.x, [m.y, m.z]], letters)));
      assert.ok(written(m.tree, letters).includes(written([[m.x, m.y], m.z], letters)));
      assert.ok(Number.isInteger(subtract(m.tree, v)));
    }
  }
  assert.equal(subtract([1, [2, 3]], [0, 1, 1, 1]), 1);
});

test("tables on two and three letters: a group exactly when the left halves hold, or the right ones, or when one can cancel", () => {
  const tables = [...lists(4, 2).map((l): Table => [l.slice(0, 2), l.slice(2)]), ...lists(9, 3).map((l): Table => [l.slice(0, 3), l.slice(3, 6), l.slice(6)])];
  let [groups, semi] = [0, 0];
  for (const t of tables) {
    if (bracketsMatter(t)) {
      assert.ok(!isGroup(t));
      continue;
    }
    semi++;
    const by = t.map((_, e) => halves(t, e));
    const g = isGroup(t);
    if (g) groups++;
    assert.equal(g, by.some((h) => h.left < 0 && h.before < 0));
    assert.equal(g, by.some((h) => h.right < 0 && h.behind < 0));
    assert.equal(g, !cannotCancel(t, "left") && !cannotCancel(t, "right"));
  }
  // 8 associative tables on two letters and 113 on three; the group of each size can be named in 2 and in 3 ways.
  assert.deepEqual([semi, groups], [121, 5]);
});

test("circles and tails: every place once, and drawn apart from each other", () => {
  for (let n = 1; n <= 24; n++) for (let g = 0; g < n; g++) {
    const add = parts(upTo(n).map((x) => (x + g) % n));
    assert.equal(add.length, gcd(n, g));
    assert.ok(add.every((p) => !p.tail.length && p.circle.length === n / gcd(n, g)));
    const f = upTo(n).map((x) => (x * g) % n);
    const all = parts(f);
    assert.deepEqual(all.flatMap((p) => [...p.circle, ...p.tail]).sort((a, b) => a - b), upTo(n));
    assert.equal(all.some((p) => p.tail.length > 0), gcd(n, g) > 1);
    for (const p of all) {
      p.circle.forEach((x, i) => assert.equal(f[x], p.circle[(i + 1) % p.circle.length]));
      const at = [...laid(f, p, 40).values()];
      assert.equal(at.length, p.circle.length + p.tail.length);
      at.forEach(([x, y], i) => at.slice(0, i).forEach(([u, v]) => assert.ok(Math.hypot(x - u, y - v) > 39.9, `${n} ${g}`)));
    }
  }
  assert.equal(mod(-3, 12), 9);
});

test("books: the arrangements that are reached are those that keep every group of places", () => {
  for (let n = 1; n <= 4; n++) {
    const pairs = upTo(n).flatMap((i) => upTo(i).map((j): Swap => [j, i]));
    for (let s = 0; s < 2 ** pairs.length; s++) {
      const some = pairs.filter((_, i) => (s >> i) & 1);
      const groups = linked(n, some);
      assert.equal(groups.flat().length, n);
      assert.equal(reached(n, some).count, groups.reduce((p, h) => p * factorial(h.length), 1));
    }
  }
  assert.deepEqual(reached(5, [[0, 1], [1, 2], [2, 3], [3, 4]]), { count: 120, far: 10 });
});
