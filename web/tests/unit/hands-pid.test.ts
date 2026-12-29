import { test } from "node:test";
import assert from "node:assert/strict";
import { gcd } from "../../components/study/hands/numbers.ts";
import { SYSTEMS, box, cross, divisors, finished, reached, rows, solve, type Vec } from "../../components/study/hands/mod-grid/lattices.ts";
import { carrier, constants, det3, minorDivisors, product, times, transpose, type Matrix } from "../../components/study/hands/mod-grid/polynomials.ts";
import { A, B, CHANGES, area, image, least, rebase, type Two } from "../../components/study/hands/mod-grid/squares.ts";
import { above, single } from "../../components/study/hands/ring-circle/above.ts";

const span = (n: number) => Array.from({ length: 2 * n + 1 }, (_, i) => i - n);
const plane = (n: number): Vec[] => span(n).flatMap((a) => span(n).map((b): Vec => [a, b]));

test("the lowest row describes all sums of multiples", () => {
  assert.deepEqual(rows([[3, 2], [1, 4], [5, 6]]), { flat: 1, low: [0, 2] });
  assert.deepEqual(rows([[4, 6], [2, 9]]), { flat: 8, low: [6, 3] });
  for (const gens of [[[3, 2], [1, 4], [5, 6]], [[2, 2], [4, 4], [-6, -6]], [[3, 0], [5, 0], [0, 0]], [[-3, -2], [0, 4], [6, -2]]] as Vec[][]) {
    const all = rows(gens);
    const sums = new Set(span(14).flatMap((a) => span(14).flatMap((b) => span(6).map((c) => [0, 1].map((i) => a * gens[0][i] + b * gens[1][i] + c * gens[2][i]).join()))));
    for (const p of plane(4)) assert.equal(reached(all, p), sums.has(p.join()), `${JSON.stringify(gens)} ${p}`);
  }
});

test("fitting axes give the same points, and the first number divides the second", () => {
  for (const v of plane(3))
    for (const w of plane(3)) {
      const b = box(v, w);
      if (!cross(v, w)) {
        assert.equal(b, null);
        continue;
      }
      const { y1, y2, a1, a2 } = b!;
      assert.equal(cross(y1, y2), 1);
      assert.equal(a2 % a1, 0);
      const old = rows([v, w]);
      const now = rows([[a1 * y1[0], a1 * y1[1]], [a2 * y2[0], a2 * y2[1]]]);
      assert.deepEqual(now, old);
    }
});

test("each right side has a solution or a certificate, and the last entry decides", () => {
  for (const s of SYSTEMS)
    for (const b of plane(6)) {
      const { x, proof, modulo, last } = solve(s, b);
      if (x) for (const i of [0, 1]) assert.equal(s.columns.reduce((t: number, c, j): number => t + c[i] * x[j], 0), b[i]);
      else {
        assert.ok(proof!.left.every(Number.isInteger));
        assert.ok(proof!.right % proof!.over);
        assert.equal(proof!.row[0] * b[0] + proof!.row[1] * b[1], proof!.right);
      }
      assert.equal(modulo(last), !!x);
      for (const n of [2, 3, 4, 5, 6, 8]) {
        const n3: number[][] = Array.from({ length: n ** s.columns.length }, (_, k) => s.columns.map((_, j) => Math.floor(k / n ** j) % n));
        const found = n3.some((y): boolean => [0, 1].every((i): boolean => (s.columns.reduce((t, c, j) => t + c[i] * y[j], 0) - b[i]) % n === 0));
        assert.equal(modulo(n), found, `${s.name} ${b} mod ${n}`);
      }
    }
  assert.deepEqual(SYSTEMS.map((s) => solve(s, [0, 0]).last), [4, 6, 6]);
});

test("divisors of the minors, and the end of the elimination", () => {
  assert.deepEqual(divisors([[1, 2, 3], [3, 2, 1]]), [1, 4]);
  assert.deepEqual(divisors([[6, 10, 15]]), [1, null]);
  assert.ok(finished([[1, 0, 0], [0, -4, 0]]));
  assert.ok(!finished([[2, 0], [0, 3]]));
  assert.ok(!finished([[0, 0], [0, 3]]));
  assert.ok(finished([[3, 0], [0, 0]]));
});

test("free constants", () => {
  const D2 = [0, 0, 1];
  assert.equal(constants([[[1, 0, 1], D2], [D2, [-1, 0, 1]]]).free, 0);
  const four = constants([[D2, [-1]], [[-1], D2]]);
  assert.deepEqual([four.free, four.orders, four.topDet], [4, [2, 2], 1]);
  assert.equal(constants([[[1], [1]], [[2], [2]]]).free, -1);
});

test("a symmetric matrix carries every matrix to its transpose, and the minors agree", () => {
  const at = (A: Matrix, l: number) => A.map((r, i) => r.map((v, j) => (i === j ? l : 0) - v));
  const value = (p: readonly number[], l: number) => p.reduce((s, c, i) => s + c * l ** i, 0);
  let seed = 7;
  const next = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) >> 8) % 7;
  const some: Matrix[] = [[[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[2, 0, 0], [0, 2, 0], [0, 0, 3]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[1, 1, 1], [1, 1, 1], [1, 1, 1]]];
  for (let k = 0; k < 400; k++) some.push([0, 1, 2].map(() => [0, 1, 2].map(() => next() - 3)));
  for (const a of some) {
    const s = carrier(a);
    assert.deepEqual(product(s, a).map((r) => r.map((v) => v || 0)), product(transpose(a), s).map((r) => r.map((v) => v || 0)));
    assert.deepEqual(s, transpose(s));
    assert.ok(det3(s));
    const [d1, d2, d3] = minorDivisors(a);
    for (const l of [-4, 1, 6]) {
      const m = at(a, l);
      assert.equal(value(d3, l) || 0, det3(m) || 0);
      const small = [0, 1, 2].flatMap((i) => [0, 1, 2].map((j) => {
        const [r, c] = [[0, 1, 2].filter((x) => x !== i), [0, 1, 2].filter((x) => x !== j)];
        return m[r[0]][c[0]] * m[r[1]][c[1]] - m[r[0]][c[1]] * m[r[1]][c[0]];
      }));
      if (value(d2, l)) assert.ok(small.every((v) => v % value(d2, l) === 0));
      if (value(d1, l)) assert.ok(m.flat().every((v) => v % value(d1, l) === 0));
    }
    // The quotient d₃/d₂ is the minimal polynomial: it kills A.
    if (d2.length === 2) {
      const other = -(-(a[0][0] + a[1][1] + a[2][2]) - 2 * d2[0]);
      assert.deepEqual(times(d2, times(d2, [-other, 1])), [...d3]);
    }
  }
  assert.deepEqual(minorDivisors([[2, 0, 0], [0, 2, 0], [0, 0, 3]]), [[1], [-2, 1], [-12, 16, -7, 1]]);
});

test("integer matrices with the square −5", () => {
  for (const [m0, m] of [[A, 1], [B, 2]] as [Two, number][]) {
    let now = m0;
    for (const i of [0, 2, 0, 4, 2, 2, 1, 3, 0, 2]) {
      now = rebase(now, i);
      assert.deepEqual(image(now, image(now, [1, 0])).map((v) => v || 0), [-5, 0]);
      const { v, size } = least(now);
      assert.equal(size, m);
      assert.equal(Math.abs(area(now, v)), m);
      const c = Math.abs(now[1][0]);
      if (c % 5) assert.equal([1, 4].includes(c % 5), m === 1);
    }
  }
  for (const c of CHANGES) assert.equal(gcd(cross(c.to[0], c.to[1]), 0), 1);
});

test("two points above each", () => {
  const three = [0, 2, 4].map((n) => ({ n, d: 8 }));
  assert.deepEqual([0, 1, 2].map((k) => above(three, k).length), [3, 6, 12]);
  assert.deepEqual(above([{ n: 2, d: 8 }], 1), [{ n: 2, d: 16 }, { n: 10, d: 16 }]);
  assert.ok(!single(3) && single(6) && single(0));
});
