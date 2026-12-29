import assert from "node:assert/strict";
import { test } from "node:test";
import { GROUP, POLYNOMIALS, colours, move, pieces } from "../../components/study/hands/fld-adjoin/colours.ts";
import { lineOf, missed, on } from "../../components/study/hands/fld-adjoin/cover-lines.ts";
import { factors, roots } from "../../components/study/hands/fld-adjoin/quartic-roots.ts";
import { EXAMPLES, islands } from "../../components/study/hands/fld-adjoin/numberings.ts";
import { TARGETS, cubic, digits, family, mirror, pair, realRoots, sum, wholeRoots } from "../../components/study/hands/fld-draw/draw.ts";
import { FIELDS, gap, gcd, mul as times, orbits, polynomial, power, powers, size, solutions } from "../../components/study/hands/fld-finite/gf.ts";
import { bits, factorsOf, polynomialOf, run } from "../../components/study/hands/fld-finite/rules.ts";
import { common, left, sizes } from "../../components/study/hands/fld-finite/sizes.ts";
import { coordinates, exponentDigits, fromCoordinates, fromExponentDigits, normalExponent } from "../../components/study/hands/fld-finite/words.ts";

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

test("small finite fields: every element obeys x^q = x, and the powers return as the divisors say", () => {
  for (const f of Object.values(FIELDS)) {
    const q = size(f);
    assert.equal(solutions(f, q).length, q);
    for (let x = 1; x < q; x++) assert.equal(power(f, x, q - 1), 1); // so every element but 0 has an inverse
  }
  for (const q of [8, 16, 32, 64]) {
    const f = FIELDS[q];
    assert.equal(powers(f, 2).length, q - 1); // a generates
    for (let m = 1; m <= f.n; m++) {
      const s = solutions(f, 2 ** m);
      assert.equal(s.length, 2 ** gcd(m, f.n));
      assert.equal(gap(f, s), null);
    }
    for (const o of orbits(f)) assert.ok(polynomial(f, o).every((c) => c === 0 || c === 1));
  }
  assert.deepEqual(orbits(FIELDS[64]).map((o) => o.length).sort(), [1, 1, 2, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6]);
  assert.notEqual(gap(FIELDS[25], solutions(FIELDS[25], 4)), null);
});

test("beads: squaring rotates both rings", () => {
  for (const q of [8, 16, 64]) {
    const f = FIELDS[q];
    const b = power(f, 2, normalExponent(f));
    const turned = (d: number[]) => [d[d.length - 1], ...d.slice(0, -1)];
    for (let x = 0; x < q; x++) {
      const [k, c] = [exponentDigits(f, x), coordinates(f, b, x)];
      assert.equal(fromExponentDigits(f, k), x);
      assert.equal(fromCoordinates(f, b, c), x);
      assert.deepEqual(exponentDigits(f, times(f, x, x)), turned(k));
      assert.deepEqual(coordinates(f, b, times(f, x, x)), turned(c));
    }
  }
});

test("rules: the period, the windows and the factors", () => {
  assert.equal(run([1, 2, 3, 4]).length, 5);
  assert.equal(run([3, 4]).length, 15);
  assert.equal(run([3, 5]).join(""), "0000100101100111110001101110101");
  for (let n = 3; n <= 6; n++)
    for (let s = 0; s < 2 ** (n - 1); s++) {
      const back = [...Array.from({ length: n - 1 }, (_, i) => i + 1).filter((b) => (s >> (b - 1)) & 1), n];
      const [u, f] = [run(back), polynomialOf(back)];
      const parts = factorsOf(f);
      const product = parts.reduce((a, b) => bits(b).reduce((r, c, i) => (c ? r ^ (a << i) : r), 0), 1);
      assert.equal(product, f);
      if (u.length === 2 ** n - 1) {
        assert.equal(parts.length, 1);
        assert.equal(new Set(u.map((_, k) => Array.from({ length: n }, (_, i) => u[(k + i) % u.length]).join(""))).size, u.length);
      }
      assert.ok(u.length < 2 ** n);
    }
});

test("classes: the common divisor of the sizes never divides what is to be used up", () => {
  for (const [q, n] of [[2, 4], [2, 6], [3, 4], [2, 8]]) {
    assert.ok(sizes(q, n).length > 0);
    assert.notEqual((q ** n - q) % common(q, n), 0);
    assert.equal(left(q, n, []), q ** n - q);
  }
});

test("drawing: one circle, three procedures, the cubic of a quartic", () => {
  assert.deepEqual(pair(5, 6), [2, 3]);
  assert.deepEqual([digits(2.735723, 4), digits(-0.618034), digits(2 - Math.sqrt(3))], ["2.7357…", "−0.618…", "0.267…"]);
  for (const t of TARGETS) assert.ok(Math.abs(t.at(8) - t.goal) < 1e-4);
  assert.deepEqual([0, 1, 2, 3].map(TARGETS[0].degree), [1, 4, 16, 64]);
  for (let n = 0; n <= 8; n++) assert.equal(Math.log2(TARGETS[1].degree(n)) % 1, 0); // always a power of 2
  assert.equal(TARGETS[1].degree(1), 4); // cos 15°
  assert.deepEqual(cubic(-2, -5, 10, -5), [20, 0, 5, 1]);
  assert.deepEqual(wholeRoots(cubic(-2, -5, 10, -5)), []);
  assert.deepEqual(wholeRoots(cubic(0, 0, 0, -2)), [0]);
  // If f is a product of two quadratic polynomials with whole coefficients, the sum of their constant terms is a root.
  for (const [p, q, r, s] of [[1, 2, 3, 4], [-2, 3, 0, -5], [1, -1, 1, 1]]) assert.ok(wholeRoots(cubic(p + r, q + s + p * r, p * s + q * r, q * s)).includes(q + s));
  const ladders = realRoots([-5, 10, -5, -2, 1]);
  assert.ok(ladders.some((x) => Math.abs(x - 2.73572) < 1e-4));
});

test("polygons and folds", () => {
  assert.deepEqual(family(17, 2), [1, 2, 4, 8, 9, 13, 15, 16]);
  assert.ok(Math.abs(sum(17, family(17, 2)) - (Math.sqrt(17) - 1) / 2) < 1e-9);
  assert.equal(family(13, 2).length, 12);
  assert.ok(Math.abs(sum(13, family(13, 3)) - (Math.sqrt(13) - 1) / 2) < 1e-9);
  for (const [a, b, c] of [[1, -2, -1], [0, 0, -2], [0, -3, 1]])
    for (const t of [...realRoots([c, b, a, 1]), 0.3]) {
      const u = -a * t - t * t;
      assert.ok(Math.abs(mirror([a, 1], t, u)[1] + 1) < 1e-9);
      assert.equal(Math.abs(mirror([c, b], t, u)[0] + c) < 1e-6, t !== 0.3);
    }
});
