import assert from "node:assert/strict";
import { test } from "node:test";
import { group } from "../../components/study/hands/grp-centres/space.ts";
import { AXES, CLASSES, COMMITTEES, CUBE_TURNS, cycles, det, DIAGONALS, made, minus, moved, onLines, orderOf, renaming, stay, TET, TET_TURNS, times, type M2 } from "../../components/study/hands/grp-solids/solids.ts";

test("two turns of a tetrahedron never make six", () => {
  assert.deepEqual(TET_TURNS.map((t) => cycles(moved(t.q, TET))), ["(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)", ...TET_TURNS.slice(3).map((t) => cycles(moved(t.q, TET)))]);
  assert.equal(cycles(moved(TET_TURNS[6].q, TET)), "(1 2 3)");
  const sizes = new Set(TET_TURNS.flatMap((a) => TET_TURNS.map((b) => made(a.q, b.q).length)));
  assert.deepEqual([...sizes].sort((a, b) => a - b), [2, 3, 4, 12]);
});

test("the cube: 24 pictures of the diagonals, six of the axes", () => {
  const all = group(...CUBE_TURNS.map((t) => t.q));
  assert.equal(all.length, 24);
  assert.equal(new Set(all.map((q) => moved(q, DIAGONALS, true).join())).size, 24);
  const axes = all.map((q) => moved(q, AXES, true).join());
  for (const a of new Set(axes)) assert.equal(axes.filter((b) => a === b).length, 4);
  assert.deepEqual(CUBE_TURNS.map((t) => cycles(moved(t.q, DIAGONALS, true))), ["(1 2 4 3)", "(1 4)(2 3)", "(2 3 4)", "(1 2)"]);
});

test("sums of classes that divide the order", () => {
  const good = CLASSES.map((g) => {
    assert.equal(1 + g.classes.reduce((t, c) => t + c.size, 0), g.order);
    const sums = new Set(Array.from({ length: 2 ** g.classes.length }, (_, k) => 1 + g.classes.reduce((t, c, j) => t + ((k >> j) & 1 ? c.size : 0), 0)));
    return [...sums].filter((n) => g.order % n === 0).sort((a, b) => a - b);
  });
  assert.deepEqual(good, [[1, 60], [1, 4, 12], [1, 4, 12, 24]]);
});

test("48 matrices over four lines, and their orders", () => {
  const v = [0, 1, -1];
  const all = v.flatMap((a) => v.flatMap((b) => v.flatMap((c) => v.map((d): M2 => [a, b, c, d])))).filter((m) => det(m));
  assert.equal(all.length, 48);
  const by = new Map<string, M2[]>();
  for (const m of all) by.set(onLines(m).join(), [...(by.get(onLines(m).join()) ?? []), m]);
  assert.equal(by.size, 24);
  for (const [m, n] of by.values()) {
    assert.equal(minus(m).join(), n.join());
    const kind = cycles(onLines(m)).replace(/\d/g, "x");
    const want: Record<string, number[]> = { e: [1, 2], "(x x x)": [3, 6], "(x x)": [2, 2], "(x x)(x x)": [4, 4], "(x x x x)": [8, 8] };
    assert.deepEqual([orderOf(m), orderOf(n)].sort((a, b) => a - b), want[kind]);
  }
  assert.equal(all.filter((m) => orderOf(m) === 2).length, 13);
  for (const m of all.slice(0, 9)) for (const n of all) assert.deepEqual(onLines(times(m, n)), onLines(n).map((i) => onLines(m)[i]));
});

test("a renaming keeps as many committees as people", () => {
  let n = 0;
  const kept = new Set<number>();
  for (let a = 1; a < 8; a++)
    for (let b = 1; b < 8; b++)
      for (let c = 1; c < 8; c++) {
        const to = renaming(a, b, c);
        if (new Set(to).size < 7 || to.includes(0)) continue;
        n++;
        for (const l of COMMITTEES) assert.equal(l.reduce((t, x) => t ^ to[x - 1], 0), 0);
        const s = stay(to);
        assert.equal(s.people.length, s.committees.length);
        kept.add(s.people.length);
      }
  assert.equal(n, 168);
  assert.deepEqual([...kept].sort(), [0, 1, 3, 7]);
});
