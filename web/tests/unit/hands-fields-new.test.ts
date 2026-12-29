import assert from "node:assert/strict";
import { test } from "node:test";
import { GROUP, POLYNOMIALS, colours, move, pieces } from "../../components/study/hands/fld-adjoin/colours.ts";
import { lineOf, missed, on } from "../../components/study/hands/fld-adjoin/cover-lines.ts";
import { factors, roots } from "../../components/study/hands/fld-adjoin/quartic-roots.ts";
import { EXAMPLES, islands } from "../../components/study/hands/fld-adjoin/numberings.ts";

type C = [number, number];
const mul = ([a, b]: C, [c, d]: C): C => [a * c - b * d, a * d + b * c];
const close = (a: C, b: C) => Math.hypot(a[0] - b[0], a[1] - b[1]) < 1e-3;

test("two polynomials: the roots are roots, and each number obeys the double count", () => {
  assert.equal(new Set(GROUP.map((s) => `${s.a % 12} ${s.b}`)).size, 48);
  for (const { x: [n, rest], roots } of POLYNOMIALS) {
    const constant = Number(rest.replace("−", "-").replace(/ /g, ""));
    for (const { k, e, j } of roots) {
      const r = 2 ** (k / 12) * 3 ** (e / 2);
      assert.ok(close([r ** n * Math.cos((j * n * Math.PI) / 12), r ** n * Math.sin((j * n * Math.PI) / 12)], [-constant, 0]), rest);
    }
    assert.equal(new Set(GROUP.map((s) => move(s, roots[0]).j)).size, n); // one orbit: irreducible
  }
  for (const f of POLYNOMIALS)
    for (const g of POLYNOMIALS) {
      const t = colours(f.roots, g.roots);
      for (const { row, column } of pieces(t)) assert.equal(row * f.roots.length, column * g.roots.length);
      for (const r of t) assert.deepEqual([...r].sort(), [...t[0]].sort());
    }
  const degrees = (i: number, j: number) => pieces(colours(POLYNOMIALS[i].roots, POLYNOMIALS[j].roots)).map((p) => `${p.row}/${p.column}`).sort();
  assert.deepEqual(degrees(8, 2), ["1/2", "1/2", "1/2"]); // X^6 + 108 and X^3 − 2
  assert.deepEqual(degrees(7, 2), ["1/2", "2/4"]); // X^6 − 2 and X^3 − 2
  assert.deepEqual(degrees(1, 0), ["2/2"]);
});

test("islands: the law is true on the first island and on no other", () => {
  const laws: ((x: C[]) => boolean)[] = [
    () => true,
    (x) => close(x[1], [x[0][0] ** 2 - 2, 0]),
    (x) => close(x[0], [-1, 0]) && close(x[1], [0, 0]),
    (x) => close([x[0][0] + x[2][0], x[0][1] + x[2][1]], [0, 0]),
    (x) => close(x[1], mul(x[0], mul(x[0], x[0]))) && close(x[2], [-x[0][0], -x[0][1]]),
    () => true,
  ];
  const sizes = [6, 3, 1, 8, 4, 24];
  EXAMPLES.forEach(({ places, group }, k) => {
    const all = islands(group, places.length);
    all.forEach((is, i) => {
      assert.equal(is.length, sizes[k]);
      for (const p of is) assert.equal(laws[k](p.map((r) => places[r])), i === 0);
    });
    assert.equal(all.length * sizes[k], places.length === 3 ? 6 : 24);
  });
});

test("quartics: every real factorisation is right, and the roots are roots", () => {
  for (let p = -9; p <= 9; p++)
    for (let q = -9; q <= 9; q++)
      for (let r = -9; r <= 9; r++) {
        const fs = factors(p, q, r);
        assert.ok(fs.length >= 1 && fs.length <= 3, `${p} ${q} ${r}`);
        for (const { y, u, v } of fs) for (const d of [u + v - y * y - p, y * (u - v) - q, u * v - r]) assert.ok(Math.abs(d) < 1e-6, `${p} ${q} ${r}: ${d}`);
        const zs = roots(p, q, r);
        for (const z of zs) {
          const s = mul(z, z);
          const f = mul(s, s);
          assert.ok(Math.hypot(f[0] + p * s[0] + q * z[0] + r, f[1] + p * s[1] + q * z[1]) < 1e-5);
        }
        const [real, simple] = [zs.filter((z) => z[1] === 0).length, zs.every((a, i) => zs.every((b, j) => i === j || Math.hypot(a[0] - b[0], a[1] - b[1]) > 1e-4))];
        if (simple) assert.equal(fs.length, real === 4 ? 3 : 1, `${p} ${q} ${r}`);
      }
});

test("lines over a finite field: q + 1 fill the plane, and q miss one line", () => {
  for (const p of [2, 3, 5, 7]) {
    const all = Array.from({ length: p + 1 }, (_, l) => l);
    assert.equal(missed(p, all).length, 0);
    for (const l of all) {
      const left = missed(p, all.filter((x) => x !== l));
      assert.equal(left.length, p - 1);
      assert.ok(left.every(([x, y]) => on(p, l, x, y) && lineOf(p, x, y) === l));
    }
  }
});
