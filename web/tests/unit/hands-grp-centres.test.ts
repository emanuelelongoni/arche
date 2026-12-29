import assert from "node:assert/strict";
import { test } from "node:test";
import { act, group, mul, poles, read, SOLIDS, turn, type Vec } from "../../components/study/hands/grp-centres/space.ts";
import { flags, fourMoves, GROUPS, go, PATTERNS, shifts, shorter, turnsOver, type P2 } from "../../components/study/hands/grp-centres/plane.ts";

const close = (a: number[], b: number[]) => a.forEach((x, i) => assert.ok(Math.abs(x - b[i]) < 1e-9, `${a} and ${b}`));

test("a quaternion with half the angle turns by the whole angle", () => {
  close(act(turn([0, 0, 1], 90), [1, 0, 0]), [0, 1, 0]);
  close(act(turn([1, 1, 1], 120), [1, 0, 0]), [0, 1, 0]);
  const r = read(mul(turn([1, 0, 0], 90), turn([0, 1, 0], 90)));
  assert.ok(Math.abs(r.angle - 120) < 1e-9);
  close(r.axis!, [1, 1, 1].map((x) => x / Math.sqrt(3)));
});

test("the poles satisfy the equation, and the solids are kept", () => {
  const want: Record<string, number[][]> = { Cube: [[6, 4], [8, 3], [12, 2]], Brick: [[2, 2], [2, 2], [2, 2]], "Pyramid over a square": [[1, 4], [1, 4]], "Prism over a triangle": [[2, 3], [3, 2], [3, 2]], Icosahedron: [[12, 5], [20, 3], [30, 2]] };
  for (const s of SOLIDS) {
    const k = poles(s.turns);
    assert.deepEqual(k.map((x) => [x.at.length, x.order]), want[s.name], s.name);
    const n = s.turns.length;
    assert.ok(Math.abs(k.reduce((t, x) => t + 1 - 1 / x.order, 0) - (2 - 2 / n)) < 1e-9);
    for (const q of s.turns) for (const c of s.corners) assert.ok(s.corners.some((d) => Math.hypot(...act(q, c).map((x, i) => x - d[i])) < 1e-6), s.name);
    assert.ok(s.edges.length > 0);
  }
  assert.equal(group(turn([0, 0, 1] as Vec, 72)).length, 5);
});

test("four moves make a shift by (1 − A)²(p − q)", () => {
  for (const deg of [60, 90, 120, 180]) {
    const m = fourMoves([0, 0], [1, 0], deg);
    assert.equal(m[4].deg, 0);
    assert.ok(Math.abs(Math.hypot(...m[4].b) - 4 * Math.sin((deg * Math.PI) / 360) ** 2) < 1e-9);
  }
  close(go(fourMoves([0, 0], [1, 0], 120)[1], [1, 0]), [1, 0]);
});

test("only the orders 5 and from 7 on give a shorter arrow", () => {
  assert.deepEqual([3, 4, 5, 6, 7, 8, 12].map((m) => shorter(m) !== null), [false, false, true, false, true, true, true]);
  assert.ok([5, 7, 8, 12].every((m) => shorter(m)!.length < 1));
});

test("the marked centres are the centres, and the equation holds", () => {
  for (const p of PATTERNS) {
    assert.ok(Math.abs(p.kinds.reduce((t, k) => t + 1 - 1 / k.order, 0) - 2) < 1e-9);
    const n = Math.max(...p.kinds.map((k) => k.order));
    // Each kind has n / m classes up to shifts.
    for (const k of p.kinds) assert.equal(k.at.length, n / k.order, p.name);
    const det = p.a[0] * p.b[1] - p.a[1] * p.b[0];
    const inL = ([x, y]: P2) => [(x * p.b[1] - y * p.b[0]) / det, (y * p.a[0] - x * p.a[1]) / det].every((v) => Math.abs(v - Math.round(v)) < 1e-9);
    const spin = ([x, y]: P2, a: number): P2 => [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
    // The turn about 0 by a full turn over n belongs to the pattern. A turn about c with the linear part A does exactly if (1 − A)c is a shift.
    for (const k of p.kinds)
      for (const c of k.at)
        for (let j = 1; j < n; j++) {
          const r = spin(c, (2 * Math.PI * j) / n);
          assert.equal(inL([c[0] - r[0], c[1] - r[1]]), j % (n / k.order) === 0, `${p.name} ${c} ${j}`);
        }
  }
});

test("the three groups with one reflection", () => {
  assert.ok(turnsOver("pm", 0.5, 0) && !turnsOver("pm", 0.25, 0) && !turnsOver("pg", 1, 0) && turnsOver("pg", 1, 0.5) && turnsOver("cm", 0.5, 0) && !turnsOver("cm", 0.5, 0.5));
  for (const g of GROUPS) {
    const f = flags(g, 0.12, 0.09, 4, 3);
    const has = (x: number, y: number, over: boolean) => f.some((q) => q.over === over && Math.hypot(q.at[0] - x, q.at[1] - y) < 1e-9);
    // Products of elements lie in the group again: every element carries a flag in the middle to a flag.
    for (const h of [0.5, 1, 1.5, 2])
      for (const s of [0, 0.5, 1])
        if (turnsOver(g, h, s)) for (const q of f) if (q.at[0] > 0.5 && q.at[0] < 2.5 && q.at[1] > 1 && q.at[1] < 2) assert.ok(has(q.at[0] + s, 2 * h - q.at[1], !q.over), g);
    assert.ok(shifts(g, 1, 0) && shifts(g, 0, 1));
    assert.equal(shifts(g, 0.5, 0.5), g === "cm");
  }
});
