import { test as check } from "node:test";
import assert from "node:assert/strict";
import { det3, forces, isPlane, meets, minors, onEdges, plane, surface, through, verdict, wedge, type V3 } from "../../components/study/hands/lin-wedge/wedge.ts";
import { area, crossings, det, join, omega, pairings, pf, rank2, rows, sign, skew, split } from "../../components/study/hands/lin-skew/skew.ts";

const times = (A: number[][], B: number[][]) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
let seed = 7;
const die = (m = 4) => ((seed = (seed * 1103515245 + 12345) % 2147483648) % (2 * m + 1)) - m;
const rnd = (n: number, m = 4) => Array.from({ length: n }, () => Array.from({ length: n }, () => die(m)));

check("the squares of the shadows are the square of the area", () => {
  for (let i = 0; i < 200; i++) {
    const [v, w] = rnd(3);
    const dot = (a: number[], b: number[]) => a.reduce((s, x, k) => s + x * b[k], 0);
    assert.equal(wedge(v, w).reduce((s, p) => s + p * p, 0), dot(v, v) * dot(w, w) - dot(v, w) ** 2);
  }
  assert.deepEqual(wedge([1, 2, 0], [0, 2, 3]), [2, 3, 6]);
});

check("the minors of a product, and their determinant", () => {
  for (let i = 0; i < 100; i++) {
    const [A, B] = [rnd(3), rnd(3)];
    assert.deepEqual(minors(times(A, B)).flat().map((x) => x + 0), times(minors(A), minors(B)).flat().map((x) => x + 0));
    assert.equal(det3(A) + 0, det(A) + 0);
    assert.equal(det3(minors(A)) + 0, det3(A) ** 2 + 0);
  }
});

check("35 of 63 elements are planes", () => {
  let n = 0;
  for (let k = 1; k < 64; k++) {
    const p = [32, 16, 8, 4, 2, 1].map((b) => (k & b ? 1 : 0));
    const v = plane(p);
    assert.equal(Boolean(v), isPlane(p));
    n += +isPlane(p);
  }
  assert.equal(n, 35);
});

check("two forces are one force exactly if their lines lie in a plane", () => {
  for (let h = -2; h <= 2; h++)
    for (let a = -2; a <= 2; a++)
      for (let b = -2; b <= 2; b++)
        for (let c = -2; c <= 2; c++) {
          const G: V3 = [a, b, c];
          assert.equal(verdict(G, h) === "two", h !== 0 && b !== 0);
          assert.equal(forces(G, h).dot + 0, -h * b + 0);
          if (verdict(G, h) === "couple") assert.deepEqual(G, [-1, 0, 0]);
        }
});

check("the lines that meet the three edges, and the fourth line", () => {
  for (const a of [-3, -0.6, 0.3, 0.5, 2, 7.1]) {
    const [p, q, r] = onEdges(a);
    for (const t of [-1, 0, 0.3, 1, 2]) assert.ok(Math.abs(surface(p.map((x, i) => x + t * (q[i] - x)))) < 1e-9);
    const u = q.map((x, i) => x - p[i]);
    const v = r.map((x, i) => x - p[i]);
    assert.ok(wedge(u, v).every((x) => Math.abs(x) < 1e-9));
  }
  assert.deepEqual([-4, -1, 1, 2, 3, 4, 5, 8].map((c) => meets(c).length), [2, 2, 0, 0, 0, 1, 2, 2]);
  for (const c of [-4, -3, -2, -1, 4, 5, 6, 7, 8])
    for (const t of meets(c)) {
      const x = [t, t, c * t];
      assert.ok(Math.abs(surface(x)) < 1e-9);
      const a = through(x);
      assert.ok(Number.isFinite(a) && a !== 0 && a !== 1);
      const [p, q] = onEdges(a);
      assert.ok(wedge(q.map((y, i) => y - p[i]), x.map((y, i) => y - p[i])).every((y) => Math.abs(y) < 1e-8), `${c} ${t}`);
    }
});

check("the Pfaffian: square, signs, pairings, congruence", () => {
  for (let i = 0; i < 60; i++) {
    const n = i % 2 ? 4 : 6;
    const A = skew(Array.from({ length: 15 }, () => die(3)), n);
    assert.equal(pf(A) ** 2 + 0, det(A) + 0);
    const B = rnd(n, 2);
    assert.equal(pf(times(times(B, A), B[0].map((_, j) => B.map((r) => r[j])))) + 0, det(B) * pf(A) + 0);
    const all = pairings([...Array(n).keys()]);
    assert.equal(all.length, n === 4 ? 3 : 15);
    assert.equal(all.reduce((s, ps) => s + (crossings(ps) % 2 ? -1 : 1) * ps.reduce((m, [a, b]) => m * A[a][b], 1), 0) + 0, pf(A) + 0);
    for (const ps of all) assert.equal(crossings(ps) % 2 ? -1 : 1, sign(ps.flat()));
  }
  assert.deepEqual(join([[0, 1], [2, 3], [4, 5]], 0, 3), [[0, 3], [1, 2], [4, 5]]);
});

check("a pair takes two from the rank of a graph", () => {
  for (let i = 0; i < 100; i++) {
    const A = skew(Array.from({ length: 15 }, () => Math.abs(die(4)) % 2), 6).map((r) => r.map(Math.abs));
    assert.equal(rank2(A) % 2, 0);
    for (let e = 0; e < 6; e++) for (let f = 0; f < e; f++) if (A[e][f]) assert.equal(rank2(split(A, e, f)), rank2(A) - 2);
  }
});

check("the shadow on the plane of a pair is never smaller", () => {
  for (let a = -4; a <= 4; a++)
    for (let b = -4; b <= 4; b++)
      for (let w = -90; w <= 90; w += 5) {
        const R = rows(2 ** (a / 2), 2 ** (b / 2), (w * Math.PI) / 180);
        for (const [i, j, x] of [[0, 2, 1], [1, 3, 1], [0, 1, 0], [2, 3, 0], [0, 3, 0], [1, 2, 0]]) {
          assert.ok(Math.abs(omega(R[i], R[j]) - x) < 1e-9);
          assert.ok(area(R[i], R[j]) >= Math.abs(omega(R[i], R[j])) - 1e-9);
        }
      }
});
