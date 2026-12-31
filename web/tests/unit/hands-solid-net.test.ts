import assert from "node:assert/strict";
import test from "node:test";
import { along, balances, beside, contacts, invariant, knots, polygon, pyramid, solid, total } from "../../components/study/hands/geo-quotient-surfaces/solids.ts";

const ALL = [solid(0, 0), solid(1, 0), solid(2, 0), ...[3, 4, 5, 6].flatMap((n) => [polygon(n), pyramid(n)])];
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

test("the poles of a solid: their numbers satisfy the pole equation, and an orbit has N/n of them", () => {
  assert.deepEqual(ALL.slice(0, 3).map((s) => s.poles.map((p) => p.n)), [[2, 3, 3], [2, 3, 4], [2, 3, 5]]);
  assert.deepEqual(ALL.slice(0, 3).map((s) => [s.faces.length, s.edges.length]), [[4, 6], [6, 12], [20, 30]]);
  for (const s of ALL) {
    for (const p of s.poles) assert.equal(p.at.length * p.n, s.order);
    assert.ok(Math.abs(s.poles.reduce((v, p) => v + 1 - 1 / p.n, 0) - (2 - 2 / s.order)) < 1e-12);
    // A convex solid has V − E + F = 2.
    assert.equal(new Set(s.faces.flatMap((f) => f.corners)).size - s.edges.length + s.faces.length, 2);
    // Matrices, counted by the kinds that stand on the lines, with e and −e.
    assert.equal(s.poles.reduce((v, p) => v + (p.n - 1) * p.at.length, 2), 2 * s.order);
  }
});

test("crossing goes both ways, and the net is a tree", () => {
  for (const s of ALL) {
    const all = knots(s);
    const has = (list: typeof all, k: (typeof all)[number]) => list.some((x) => x.arm === k.arm && x.m === k.m);
    for (const k of all) for (const b of beside(s, k)) assert.ok(has(all, b) && has(beside(s, b), k));
    assert.equal(all.reduce((v, k) => v + beside(s, k).length, 0), 2 * (all.length - 1));
  }
});

test("orders of an invariant are whole and positive, and its curve meets only the free ends", () => {
  for (const s of ALL)
    for (const a of upTo(5))
      for (const b of upTo(5))
        for (const c of s.poles.length === 3 ? upTo(7) : [0]) {
          const e = [a, b, c].slice(0, s.poles.length);
          if (!invariant(s, e) || !total(s, e)) continue;
          for (const k of knots(s)) {
            const v = along(s, e, k);
            assert.ok(Number.isInteger(v) && v > 0);
            assert.ok(Math.abs(contacts(s, e, k) - (k.arm >= 0 && k.m === 1 ? e[k.arm] : 0)) < 1e-9);
          }
        }
});

test("which products are invariant, and which balance the net", () => {
  const [tetra, cube, icosa] = ALL;
  // Tetrahedron: b − c is a multiple of 3. Cube: a + c is even. Icosahedron: all.
  for (const a of upTo(5))
    for (const b of upTo(5))
      for (const c of upTo(5)) {
        assert.equal(invariant(tetra, [a, b, c]), (b - c) % 3 === 0);
        assert.equal(invariant(cube, [a, b, c]), (a + c) % 2 === 0);
        assert.ok(invariant(icosa, [a, b, c]));
      }
  for (const [s, e] of [[tetra, [1, 0, 0]], [cube, [0, 1, 0]], [icosa, [0, 0, 1]], [pyramid(4), [1, 1]]] as const) {
    assert.ok(balances(s, [...e]));
    assert.equal(knots(s).reduce((v, k) => v + along(s, [...e], k) ** 2, 1), 2 * s.order);
  }
  for (const n of [3, 4, 5, 6]) for (const a of upTo(5)) for (const b of upTo(5)) for (const c of upTo(7)) assert.ok(!invariant(polygon(n), [a, b, c]) || !balances(polygon(n), [a, b, c]));
});
