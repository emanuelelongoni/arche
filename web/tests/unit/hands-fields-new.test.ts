import assert from "node:assert/strict";
import { test } from "node:test";
import { GROUP, POLYNOMIALS, colours, move, pieces } from "../../components/study/hands/fld-adjoin/colours.ts";
import { lineOf, missed, on } from "../../components/study/hands/fld-adjoin/cover-lines.ts";
import { cubic as realCubic, factors, roots } from "../../components/study/hands/fld-adjoin/quartic-roots.ts";
import { EXAMPLES, islands } from "../../components/study/hands/fld-adjoin/numberings.ts";
import { TARGETS, cubic, digits, family, mirror, pair, realRoots, sum, wholeRoots } from "../../components/study/hands/fld-draw/draw.ts";
import { ELEMENTS, POLYNOMIALS as SEVERAL, afterPowers, derivative, different, images, packed, parts, repeated } from "../../components/study/hands/fld-layers/layers.ts";
import { FIELDS as TEN, LINES, SUBSTITUTIONS, SYMMETRIES, after, apply, beside, bunches, carried, crowds, fieldOf, images as moved, j, move as shift, no, orbit as imagesOf, order, plus, point, q, same, six, spots, sum as cornerSum, times as product, touching, undo, value, type Num } from "../../components/study/hands/fld-between/between.ts";
import { DIRECTIONS, own, total, type Mono } from "../../components/study/hands/fld-layers/lines.ts";
import { FIELDS, gap, gcd, mul as times, orbits, polynomial, power, powers, size, solutions } from "../../components/study/hands/fld-finite/gf.ts";
import { bits, factorsOf, polynomialOf, run } from "../../components/study/hands/fld-finite/rules.ts";
import { common, left, sizes } from "../../components/study/hands/fld-finite/sizes.ts";
import { coordinates, exponentDigits, fromCoordinates, fromExponentDigits, normalExponent } from "../../components/study/hands/fld-finite/words.ts";
import { ELEMENTARY, EQUATIONS as ASKED, EXPRESSIONS, GROUPS, PERMUTATIONS, ask, even, heads, orbit, others, pattern, reduction, shadow } from "../../components/study/hands/fld-ask/ask.ts";
import { type Own, decimals, discriminant, equal, away, half, numbers, factors as ownFactors, roots as ownRoots, sums, symmetries, together, which } from "../../components/study/hands/fld-ask/quartic.ts";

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

test("layers: how often a root is repeated, and which power is separable", () => {
  assert.deepEqual([0, 2, 3, 5].map((p) => repeated(SEVERAL[0], p)), [1, 2, 3, 1]);
  assert.deepEqual([2, 3].map((p) => repeated(SEVERAL[2], p)), [1, 3]);
  assert.deepEqual([2, 3].map((p) => repeated(SEVERAL[4], p)), [2, 1]);
  for (const f of SEVERAL) assert.equal(f[f.length - 1].t, 1);
  const f = [{ x: 4 }, { x: 2, s: 1 }, { x: 0, t: 1 }];
  assert.deepEqual(afterPowers(f, 2, 1).map((c) => c.x), [2, 1, 0]);
  assert.deepEqual(afterPowers(f, 2, 2).map((c) => [c.x, c.s ?? 0, c.t ?? 0]), [[2, 0, 0], [1, 2, 0], [0, 0, 2]]);
});

test("layers: the digits decide how many images are different", () => {
  let good = 0;
  for (let b = 0; b < 10; b++)
    for (let c = 0; c < 10; c++)
      for (let d = 0; d < 10; d++) {
        const n = new Set(images(b, c, d).map((z) => z.at.toFixed(9).replace("-0.000000000", "0.000000000"))).size;
        assert.equal(n, different(b, c, d));
        good += n === 4 ? 1 : 0;
      }
  assert.equal(good, 972);
});

test("layers: derivatives modulo 3 read off the coordinates", () => {
  for (let k = 0; k < 3 ** 7; k += 5) {
    const f = Array.from({ length: 7 }, (_, i) => Math.floor(k / 3 ** i) % 3);
    const [, v, w] = parts(f);
    const [f1, f2] = [derivative(f), derivative(derivative(f))];
    assert.deepEqual(w.slice(2), f2.map((c) => (3 - c) % 3)); // w = −f″
    const x = [0, ...w.slice(2)].map((c) => (2 * c) % 3); // 2wx
    assert.deepEqual(v.slice(1), f1.map((c, i) => (c - (x[i] ?? 0) + 3) % 3)); // v = f′ − 2wx
  }
});

test("layers: generators of a field with two cube roots and i", () => {
  const at = (...names: string[]) => packed(names.map((n) => ELEMENTS.findIndex((e) => e.name === n)));
  assert.deepEqual(at("b", "i"), { n: 1, i: true, degree: 6, few: ["b + i"] });
  assert.deepEqual(at("b", "bc", "c + i"), { n: 2, i: true, degree: 18, few: ["b + i", "bc"] });
  assert.equal(at("b", "b + i").n, 1);
  assert.deepEqual(at().few, []);
});

test("six functions: the sum and the product are constant, and j is shared", () => {
  for (const start of [q(3, 1), q(5, 1), q(2, 1), q(-7, 4)]) {
    const all = six(start);
    assert.deepEqual(all.reduce(plus, [0, 1]), [3, 1]);
    assert.deepEqual(all.reduce(product, [1, 1]), [1, 1]);
    const squares = value(all.reduce((s, x) => plus(s, product(x, x)), [0, 1] as [number, number]));
    for (const x of all) assert.ok(Math.abs(2 * j(value(x)) - 3 - squares) < 1e-6);
  }
});

test("ten fields: symmetries form a group, fields match subgroups, and copies match conjugates", () => {
  const z: Num = [[1, 2], [3, -1], [0, 5], [2, 2]];
  for (const s of SYMMETRIES) {
    assert.equal(no(after(s, undo(s))), 0);
    for (const t of SYMMETRIES) assert.ok(same(shift(after(s, t), z), shift(s, shift(t, z))));
  }
  const subgroups = new Set<string>();
  for (let k = 1; k < 256; k += 2) {
    const h = SYMMETRIES.filter((s) => (k >> no(s)) & 1);
    if (h.every((s) => h.every((t) => (k >> no(after(s, t))) & 1))) subgroups.add(h.map(no).join());
  }
  assert.equal(subgroups.size, 10);
  assert.deepEqual([...subgroups].sort(), TEN.map((f) => f.group.join()).sort());
  assert.equal(LINES.length, 15);
  const q1 = SYMMETRIES[1];
  assert.deepEqual([1, 2, 3, 4, 5].map((f) => carried(q1, f)), [2, 1, 3, 5, 4]);
  assert.equal(fieldOf([0, 1, 2, 3]), 7);
});

test("corners: modulo 7 two images exactly for the squares and for the other three exponents, and the sums are the two roots", () => {
  const two = Array.from({ length: 63 }, (_, m) => [1, 2, 3, 4, 5, 6].filter((k) => ((m + 1) >> (k - 1)) & 1)).filter((s) => moved(7, s).length === 2);
  assert.deepEqual(two, [[1, 2, 4], [3, 5, 6]]);
  assert.equal(moved(7, [1, 2, 3]).length, 6);
  const [x, y] = cornerSum(7, [1, 2, 4]);
  assert.ok(Math.abs(x + 0.5) < 1e-9 && Math.abs(y - Math.sqrt(7) / 2) < 1e-9);
});

test("substitutions: the order, and the start comes back", () => {
  assert.deepEqual(SUBSTITUTIONS.map((s) => order(s.m)), [0, 2, 2, 3, 4, 0]);
  for (const s of SUBSTITUTIONS) {
    let v = q(5, 1);
    for (let k = 0; k < order(s.m); k++) v = apply(s.m, v);
    assert.deepEqual(v, [5, 1]);
  }
});

test("lines of derivations: D(c) in characteristic 2", () => {
  const D = (c: Mono[]) => own(total(c)).map((m) => m.join(" "));
  assert.deepEqual(D([[1, 0]]), ["0 0"]);
  assert.deepEqual(D([[0, 1]]), ["0 1"]);
  assert.deepEqual(D([[-1, 1]]), []);
  assert.deepEqual(D([[2, 0]]), []);
  assert.deepEqual(D([[0, 0], [0, 0]]), []);
  assert.equal(DIRECTIONS.length, 6);
});

test("stairs: the leading term is removed until nothing is left", () => {
  const cubes = reduction(orbit([3, 0, 0]));
  assert.deepEqual(cubes.map((r) => [r.c, r.s.join()]), [[1, "3,0,0"], [-3, "1,1,0"], [3, "0,0,1"]]);
  assert.equal(heads(cubes[2].left).length, 0);
  assert.equal(ELEMENTARY.length, 3);
});

test("cubics: with a square discriminant the formula gives the other two roots", () => {
  assert.equal(others(-7, 7).D, 49);
  assert.equal(others(0, -2).square, false);
  for (const [p, r] of [[-7, 7], [-3, 1]]) {
    const { square, b } = others(p, r);
    assert.ok(square);
    let [low, high] = [-5, -Math.sqrt(-p / 3)];
    for (let k = 0; k < 80; k++) { const m = (low + high) / 2; if (m ** 3 + p * m + r < 0) low = m; else high = m; }
    const roots = [low, ...b.map((c) => c.reduce((v, [n, d]) => v * low + n / d, 0))];
    for (const x of roots) assert.ok(Math.abs(x ** 3 + p * x + r) < 1e-6);
    assert.ok(Math.abs(roots[0] + roots[1] + roots[2]) < 1e-6 && Math.abs(roots[1] - roots[2]) > 0.1);
  }
  // The arrows of the tool: the first formula leads from the smallest root to the largest, then to the middle one.
  let seen = 0;
  for (let p = -13; p <= 6; p++) for (let q = -13; q <= 13; q++) {
    const { square, b } = others(p, q);
    if (!square || wholeRoots([q, p, 0, 1]).length) continue;
    const x = realCubic(0, p, q).sort((u, v) => u - v);
    [[0, 2], [2, 1], [1, 0]].forEach(([i, k]) => assert.ok(Math.abs(b[0].reduce((v, [n, d]) => v * x[i] + n / d, 0) - x[k]) < 1e-5));
    seen++;
  }
  assert.equal(seen, 10);
});

test("four roots: groups, their shadows on the pairings, and the values of expressions", () => {
  const sizes = GROUPS.map((g) => PERMUTATIONS.filter(g.has).length);
  assert.deepEqual(sizes, [24, 12, 8, 4, 4]);
  assert.deepEqual(GROUPS.map((g) => new Set(PERMUTATIONS.filter(g.has).map((s) => shadow(s).join())).size), [6, 3, 2, 2, 1]);
  const after = (s: number[], t: number[]) => t.map((i) => s[i]);
  for (const g of GROUPS) for (const s of PERMUTATIONS.filter(g.has)) for (const t of PERMUTATIONS.filter(g.has)) assert.ok(g.has(after(s, t)));
  assert.equal(PERMUTATIONS.filter(even).length, 12);
  const free: [number, number][] = [[0.3, 1.1], [2.7, -0.4], [-1.9, 0.6], [0.8, -2.3]];
  assert.deepEqual(EXPRESSIONS.map((_, i) => ask(i, free, () => true).values), [3, 6, 6, 12]);
  assert.deepEqual(ask(0, free, GROUPS[4].has).orbits, [1, 1, 1]);
});

test("primes: degrees of the factors, and multiple roots are refused", () => {
  assert.deepEqual(pattern(ASKED[0].f, 2), [3, 2]);
  assert.deepEqual(pattern(ASKED[0].f, 5), [5]);
  assert.equal(pattern([1, 0, 0, 0, 1], 2), null);
  for (const p of [3, 5, 7, 11, 13, 17]) assert.deepEqual(pattern([1, 0, 0, 0, 1], p), p % 8 === 1 ? [1, 1, 1, 1] : [2, 2]);
  assert.deepEqual(pattern([-2, 0, 0, 0, 0, 1], 7), [4, 1]);
});

test("an equation of the reader's own: its group, its powers and its table", () => {
  const all: [Own, number, number][] = [[{ p: 0, q: -1, r: -1 }, 0, 24], [{ p: 0, q: 8, r: 12 }, 1, 12], [{ p: 0, q: 0, r: -2 }, 2, 8], [{ p: -5, q: 0, r: 5 }, 3, 4], [{ p: 0, q: 0, r: 1 }, 4, 4]];
  for (const [f, g, n] of all) {
    assert.equal(ownFactors(f), null);
    assert.equal(which(f), g);
    const at = ownRoots(f);
    for (const [x, y] of at) {
      const [u, v] = [x * x - y * y, 2 * x * y];
      assert.ok(Math.hypot(u * u - v * v + f.p * u + f.q * x + f.r, 2 * u * v + f.p * v + f.q * y) < 1e-6);
    }
    const G = symmetries(f, at);
    assert.equal(G.length, n);
    // The table is a group.
    for (const s of G) for (const t of G) assert.ok(G.some((u) => u.join() === s.map((i) => t[i]).join()));
  }
  // Opposite roots of x⁴ − 2 stay opposite.
  const at = ownRoots({ p: 0, q: 0, r: -2 });
  const opposite = (i: number, k: number) => Math.hypot(at[i][0] + at[k][0], at[i][1] + at[k][1]) < 1e-9;
  for (const s of symmetries({ p: 0, q: 0, r: -2 }, at)) for (let i = 0; i < 4; i++) for (let k = 0; k < 4; k++) assert.equal(opposite(i, k), opposite(s[i], s[k]));
  assert.equal(ownFactors({ p: 0, q: 0, r: 4 })?.length, 2);
  assert.equal(discriminant({ p: 0, q: 8, r: 12 }), 576 ** 2);
  const P = sums({ p: 2, q: -3, r: 5 }, 13);
  for (const p of [2, 3, 5, 7, 11, 13]) assert.equal(Math.abs(P[p] % p), 0);
});

test("an equation of one's own: roots that are equal or touch in the picture keep their numbers", () => {
  assert.deepEqual(equal({ p: 0, q: 0, r: 0 }, ownRoots({ p: 0, q: 0, r: 0 })), ["The roots 1, 2, 3 and 4 are equal."]);
  assert.equal(equal({ p: -2, q: 0, r: 1 }, ownRoots({ p: -2, q: 0, r: 1 })).length, 2);
  assert.deepEqual(equal({ p: 0, q: -1, r: -1 }, ownRoots({ p: 0, q: -1, r: -1 })), []);
  for (let p = -12; p <= 12; p++) for (let q = -12; q <= 12; q++) for (let r = -12; r <= 12; r++) {
    const at = ownRoots({ p, q, r }), far = Math.max(1.2, ...at.map(([x, y]) => Math.max(Math.abs(x) / 2, Math.abs(y))));
    const points = at.map(([x, y]) => [170 + (62 * x) / far, 80 - (62 * y) / far]), all = numbers(points, 80, 170);
    for (const l of all) {
      // A label stands inside the picture, clear of all marks, and nearest to its own.
      const own = l.text.split(", ").map((n) => points[+n - 1]), least = Math.min(...own.map((p) => away(p, l)));
      assert(l.y >= 12 && l.y <= 158 && l.x - half(l.text) >= 0 && l.x + half(l.text) <= 340 && points.every((o) => away(o, l) >= 7.5), `${p} ${q} ${r}: ${JSON.stringify(l)}`);
      assert(points.every((o) => own.includes(o) || away(o, l) > least), `${p} ${q} ${r}: ${JSON.stringify(l)} at another mark`);
    }
    assert.deepEqual(all.flatMap((a) => a.text.split(", ")).sort(), ["1", "2", "3", "4"]);
    assert.equal(equal({ p, q, r }, at).length > 0, discriminant({ p, q, r }) === 0);
    if (discriminant({ p, q, r })) assert.equal(new Set(at.map(decimals)).size, 4, `${p} ${q} ${r}`);
    assert.equal(together(all, at).length, all.filter((a) => a.text.length > 1).reduce((n, a) => n + a.text.split(", ").length, 0));
    all.forEach((a, i) => all.slice(i + 1).forEach((b) => assert(Math.abs(a.y - b.y) >= 17 || Math.abs(a.x - b.x) >= half(a.text) + half(b.text), `${p} ${q} ${r}: ${JSON.stringify([a, b])}`)));
  }
});

test("the images of a number: as many as its degree, and marks that overlap are counted together", () => {
  const terms = [[1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [3, 1], [0, 1]];
  for (let m = 0; m < 128; m++) {
    const z: Num = [[0, 0], [0, 0], [0, 0], [0, 0]];
    terms.forEach(([a, b], k) => { if ((m >> k) & 1) z[a][b] = 1; });
    const all = imagesOf(z), fix = SYMMETRIES.filter((s) => same(shift(s, z), z)).length;
    assert.equal(all.length * fix, 8);
    const places = all.map(point), groups = bunches(places, 0.3);
    assert.equal(groups.flat().length, all.length);
    groups.forEach((g, i) => groups.slice(i + 1).forEach((h) => g.forEach((a) => h.forEach((b) => assert(Math.hypot(a[0] - b[0], a[1] - b[1]) >= 0.3)))));
  }
});

test("the numbers at marks that overlap: each stands free, and its line meets only its own marks", () => {
  const gap = (a: number[], b: number[]) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  // The marks that one reaches from the mark k by steps between marks that touch or overlap.
  const groupOf = (places: number[][], k: number) => {
    const seen = new Set([k]);
    for (const a of seen) places.forEach((q, b) => { if (gap(places[a], q) <= (a && b ? 11.8 : 12.9) + 1e-9) seen.add(b); });
    return seen;
  };
  const look = (points: number[][], c: number, least: number, reach: number, name: string) => {
    const places = spots(points, c, least, reach), far = Math.max(least, ...points.map((p) => Math.hypot(p[0], p[1])));
    // The marks stand where the components draw them, and this is the right place up to the rounding.
    points.forEach(([x, y], k) => assert(gap(places[k], [c + (reach * x) / far, c - (reach * y) / far]) < 0.008));
    const labels = crowds(places, c);
    const overlap = places.some((a, i) => places.some((b, k) => i < k && gap(a, b) < (i ? 5.9 : 7) + 5.9 + 1e-9));
    assert.equal(labels.length > 0, overlap, `${name}: overlap without a number`);
    labels.forEach((l, i) => {
      const at = [l.x, l.y], own = touching(places).find((b) => b.includes(l.to))!, others = places.filter((p) => !own.includes(p));
      assert.equal(own.length, l.n);
      assert.equal(groupOf(places, places.indexOf(l.to)).size, l.n, `${name}: another number of marks in the group`);
      assert(own.every((p) => gap(p, at) >= 14.9), `${name}: on its own marks`);
      assert(others.every((p) => gap(p, at) >= 14.9 && beside(p, at, l.to) >= 7.9), `${name}: at another mark`);
      assert(Math.max(Math.abs(l.x - c), Math.abs(l.y - c)) <= c - 8.9, `${name}: outside`);
      labels.slice(i + 1).forEach((m) => assert(gap([m.x, m.y], at) >= 15.9, `${name}: two numbers`));
    });
  };
  const terms = [[1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [3, 1], [0, 1]];
  for (let m = 0; m < 128; m++) {
    const z: Num = [[0, 0], [0, 0], [0, 0], [0, 0]];
    terms.forEach(([a, b], k) => { if ((m >> k) & 1) z[a][b] = 1; });
    look(imagesOf(z).map(point), 100, 1.2, 76, `terms ${m}`);
  }
  for (const p of [5, 7, 11, 13]) for (let m = 1; m < 2 ** (p - 1); m++) {
    const s = Array.from({ length: p - 1 }, (_, k) => k + 1).filter((k) => (m >> (k - 1)) & 1);
    look(moved(p, s).map((t) => cornerSum(p, t)), 110, 1.4, 84, `${p} corners ${s}`);
  }
});
