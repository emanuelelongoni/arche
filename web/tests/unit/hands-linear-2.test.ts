import assert from "node:assert/strict";
import test from "node:test";
import { area, plus, slide, type P2 } from "../../components/study/hands/lin-det/areas.ts";
import { black, flip, kasteleyn, shape, sign as parity, termOf, tilings, twin, ways, W } from "../../components/study/hands/lin-det/pairings.ts";
import { PICKS, sign, total, way } from "../../components/study/hands/lin-det/terms.ts";
import { differences, through, value } from "../../components/study/hands/lin-det/through.ts";
import { clock, column, mod, reach } from "../../components/study/hands/lin-det/whole.ts";
import { send } from "../../components/study/hands/lin-det/areas.ts";
import { direction, meet, mod as clockMod, points, squares, start } from "../../components/study/hands/lin-forms/conic.ts";
import { across, corners, diagonal, disc, full, pair, signs, square, value3, witness, type Sym3 } from "../../components/study/hands/lin-forms/quadratic.ts";
import { after, axes, axisOf, below, flip as flipped, normal as normalMatrix, put as put3, root, tent, through as throughSym, times as matrixTimes, triangles, turn as turnAbout, turned, wide } from "../../components/study/hands/lin-spectral/plane2.ts";
import { system } from "../../components/study/hands/lin-spectral/tests3.ts";
import { eigen, send as sendBy, singular, unit } from "../../components/study/hands/lin-svd/plane.ts";
import { apart, guess, keep, normal as normalNumbers, polar, terms } from "../../components/study/hands/lin-svd/table.ts";
import { fromLosses, left, losses, oddTwice, pairs } from "../../components/study/hands/lin-canonical/chains.ts";
import { area as wholeArea, blocks, jordan, least, parts as fourParts } from "../../components/study/hands/lin-canonical/forms.ts";
import { SIX, complement, many, minimal, name as nameOf, own as ownPolynomial } from "../../components/study/hands/lin-canonical/two.ts";
import { angles, characteristic, common, companion, cut, inBasis, roots, shortest, side, sum as sideSum, type P } from "../../components/study/hands/lin-tensors/tables.ts";
import { LONG, along, apply, best, by, cost, det, dot, mean, num, perp, split, tests, type Gram } from "../../components/study/hands/lin-nearest/right.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const all = <T,>(n: number, from: T[]): T[][] => (n ? all(n - 1, from).flatMap((l) => from.map((x) => [...l, x])) : [[]]);
const some = (l: unknown[], step: number) => l.filter((_, i) => i % step === 0);

test("a slide keeps the area, stays on its line, and stops where the side is upright or flat", () => {
  for (const [a, b, c, d, x, y] of some(all(6, [-3, -1, 0, 2]), 5) as number[][]) {
    const [v, w]: P2[] = [[a, b], [c, d]];
    const to = slide(v, w, [x, y], 0.2, 5);
    assert.ok(Math.abs(area(to, w) - area(v, w)) < 1e-9);
    assert.ok(Math.abs(area(plus(to, v, -1), w)) < 1e-9);
  }
  assert.deepEqual(slide([1, 2], [3, 1], [0.05, 1.7], 0.2, 5).map((x) => Math.round(x * 1e6) / 1e6), [0, 1.666667]);
});

test("the 27 terms add up to the determinant, and the signs belong to the orders", () => {
  assert.equal(PICKS.filter((p) => sign(p)).length, 6);
  for (const p of PICKS.filter((q) => sign(q))) {
    assert.equal(sign(p), parity(p));
    assert.deepEqual(way(p).at(-1), [0, 1, 2]);
  }
  for (const m of some(all(9, [-2, 0, 1]), 31) as number[][]) {
    const [u, v, w] = [m.slice(0, 3), m.slice(3, 6), m.slice(6)];
    const cross = [v[1] * w[2] - v[2] * w[1], v[2] * w[0] - v[0] * w[2], v[0] * w[1] - v[1] * w[0]];
    assert.equal(total([u, v, w]), u[0] * cross[0] + u[1] * cross[1] + u[2] * cross[2] || 0);
  }
});

test("right sides that whole numbers reach, against all small sums", () => {
  const wide = upTo(61).map((i) => i - 30);
  for (const [a, b, c, d] of some(all(4, [-4, -3, -1, 0, 2, 4]), 7) as number[][]) {
    const sums = new Set(wide.flatMap((x) => wide.map((y) => [x * a + y * c, x * b + y * d].join())));
    let hits = 0;
    for (const x of upTo(9)) for (const y of upTo(9)) {
      const to: P2 = [x - 4, y - 4];
      const r = reach([a, b], [c, d], to);
      assert.equal(!!r, sums.has(to.join()), `${[a, b, c, d]} to ${to}`);
      if (r) assert.equal([r[0] * a + r[1] * c, r[0] * b + r[1] * d].join(), to.join());
      if (r) hits++;
    }
    assert.ok(hits > 0);
  }
});

test("modulo n: the inverse, the column of the proof, and the two counts", () => {
  for (const n of [2, 4, 6, 9, 12])
    for (const [a, b, c, d] of some(all(4, [-3, 0, 1, 2, 4]), 11) as number[][]) {
      const m = { a, b, c, d };
      const k = clock(m, n);
      assert.equal(k.zero.size * k.image.size, n * n);
      assert.equal(k.inverse !== undefined, k.zero.size === 1);
      assert.notEqual(k.inverse === undefined, k.kills === undefined);
      if (k.kills !== undefined) {
        const x = column(m, k.kills, n);
        assert.ok(x.some(Boolean));
        assert.ok(send(m, x).every((v) => mod(v, n) === 0));
      }
    }
});

test("the polynomial through points", () => {
  const p: P2[] = [[-3, -2], [-1, 2], [1, -1], [3, 2], [4, 4]];
  for (const n of upTo(6)) p.slice(0, n).forEach(([x, y]) => assert.ok(Math.abs(value(through(p.slice(0, n))!, x) - y) < 1e-9));
  assert.equal(through([[1, 1], [1, 2]]), null);
  assert.deepEqual(differences([[1, 0], [3, 0], [7, 0]]), [2, 6, 4]);
});

test("ways and tilings: the sums with and without signs, and the determinant that counts", () => {
  assert.equal(ways(upTo(5).map(() => upTo(5).map(() => true))).length, 120);
  let regions = 0;
  for (const seed of upTo(400)) {
    const on = new Set(upTo(24).filter((s) => (Math.imul(seed + 1, 2654435761 + s * 40503) >>> 13) % 7 > 1));
    const { whole, hole } = shape(on);
    const [t, k] = [tilings(on), kasteleyn(on)];
    if (k === null) assert.equal(t.length, 0);
    const terms = [0, 1, 2, 3].map((p) => t.filter((x) => termOf(on, x) === p).length);
    if (k !== null) assert.equal(k, Math.round(Math.hypot(terms[0] - terms[2], terms[1] - terms[3])));
    if (whole && !hole && k !== null) {
      regions++;
      assert.equal(k, t.length);
    }
    for (const x of t.slice(0, 5)) for (const d of x) {
      const o = twin(x, d);
      if (!o) continue;
      const f = flip(x, d, o);
      assert.ok(t.some((y) => y.join(";") === f.join(";")));
      assert.equal(termOf(on, f), termOf(on, x));
    }
  }
  assert.ok(regions > 5);
  const ring = new Set([0, 1, 2, W, W + 2, 2 * W, 2 * W + 1, 2 * W + 2]);
  assert.deepEqual([tilings(ring).length, kasteleyn(ring), shape(ring).hole], [2, 0, true]);
  assert.equal(tilings(new Set(upTo(24))).length, 281);
  assert.ok(black(0));
});

const four = all(4, [-2, -1, 0, 1, 3]) as number[][];
const forms = all(3, [-3, -1, 0, 1, 2]) as number[][];

test("a form is a sum of two squares as soon as one begins with a good vector, and its signs do not change", () => {
  for (const [a, h, c] of forms) {
    const f = { a, h, c };
    const { plus: p, minus: m } = signs(f);
    for (const e of all(2, [-2, -1, 0, 1, 3]) as P2[]) {
      const n = square(f, e);
      if (!n) continue;
      const g = across(f, e)!;
      const k = square(f, g);
      assert.equal(pair(f, e, g), 0);
      assert.equal(n * k || 0, disc(f) * (e[0] * g[1] - e[1] * g[0]) ** 2 || 0);
      assert.notEqual(e[0] * g[1] - e[1] * g[0], 0);
      assert.deepEqual([[n, k].filter((x) => x > 0).length, [n, k].filter((x) => x < 0).length], [p, m]);
    }
  }
});

test("corner determinants, completed squares and values tell the same signs", () => {
  for (const m of some(all(6, [-2, -1, 0, 1, 3]), 7) as Sym3[]) {
    const A = full(m);
    const d = corners(A);
    const c = diagonal(A);
    const [plus, minus] = [c.filter((x) => x[0] > 0).length, c.filter((x) => x[0] < 0).length];
    assert.equal(c.length, 3);
    if (d.every(Boolean)) {
      const r = [d[0], d[0] * d[1], d[1] * d[2]];
      assert.deepEqual([r.filter((x) => x > 0).length, r.filter((x) => x < 0).length], [plus, minus]);
    }
    assert.equal(Math.sign(d[2]) || 0, Math.sign(c.reduce((p, x) => p * x[0], 1)) || 0);
    assert.equal(d.every((x) => x > 0), plus === 3);
    // What the page shows as an example must exist whenever it speaks of one.
    if (minus) assert.ok(value3(A, witness(A, true)!) < 0);
    else if (plus < 3) assert.equal(value3(A, witness(A, false)!), 0);
    else assert.equal(witness(A, false), null);
  }
});

test("a conic has as many points as its lines say, and the two sets always meet", () => {
  for (const s of [3, 5, 7, 11, 13])
    for (let a = 1; a < s; a++)
      for (let b = 1; b < s; b++) {
        const split = squares(s).has(clockMod(-a * b, s));
        for (let c = 0; c < s; c++) {
          const on = points(a, b, c, s);
          if (!c) assert.equal(on.length, split ? 2 * s - 1 : 1);
          else {
            assert.equal(on.length, split ? s - 1 : s + 1);
            if (s > 7) continue;
            const P = start(on, s);
            const seen = upTo(s + 1).map((k) => meet(a, b, s, P, direction(k, s)));
            assert.deepEqual([...seen.flatMap((m) => (m.second ? [m.second.join()] : [])), P.join()].sort(), on.map((p) => p.join()).sort());
            assert.equal(seen.filter((m) => !m.q).length, split ? 2 : 0);
            assert.equal(seen.filter((m) => m.q && !m.beta).length, 1);
          }
        }
      }
});

test("a perpendicular line, and the two parts of a vector", () => {
  const grams: Gram[] = [[[0, 1], [1, 0]], [[1, 0], [0, 1]], [[1, 0], [0, -1]], [[0, 1], [-1, 0]], [[1, 0], [0, 0]]];
  for (const G of grams)
    for (const [a, b, c, d] of four) {
      const [v, w]: P2[] = [[a, b], [c, d]];
      const p = perp(G, v);
      if (p) assert.equal(by(G, v, p), 0);
      else for (const e of [[1, 0], [0, 1]] as P2[]) assert.equal(by(G, v, e), 0);
      const x = split(G, v, w);
      assert.equal(!x, by(G, v, v) === 0);
      if (x) assert.ok(Math.abs(by(G, v, x.r.map(num) as P2)) < 1e-9 && Math.abs(num(x.c) * a + num(x.r[0]) - c) < 1e-9);
    }
});

test("lengths, shadows and slanted light", () => {
  for (const [a, b, c, d] of four) {
    const [v, w]: P2[] = [[a, b], [c, d]];
    assert.equal(dot(v, w) ** 2 + det(v, w) ** 2, dot(v, v) * dot(w, w));
    assert.equal(LONG[0]([a + c, b + d]) + LONG[0]([a - c, b - d]), 2 * LONG[0](v) + 2 * LONG[0](w));
    const P = along(w, v);
    assert.equal(!P, det(v, w) === 0);
    if (!P) continue;
    assert.equal(P[0][1].join() === P[1][0].join(), dot(v, w) === 0);
    assert.deepEqual(apply(P, w).map(num), w);
    assert.deepEqual(apply(P, v).map((x) => num(x) || 0), [0, 0]);
  }
});

test("the best line has two right angles and the least sum of squares", () => {
  for (const [a, b, c, d] of some(all(4, [0, 1, 2, 4]), 3) as number[][])
    for (const e of [0, 3]) {
      const pts: P2[] = [[a, b], [c, d], [e, 1]];
      const l = best(pts);
      assert.deepEqual(tests(pts, l).map((x) => x[0]), [0, 0]);
      for (const [p, q] of all(2, [-1, 0, 0.5, 2]) as P2[]) {
        const other = { c: [p * 2, 2] as const, d: [q * 2, 2] as const };
        assert.ok(num(cost(pts, l)) <= num(cost(pts, other)) + 1e-9);
        if (a === c && c === e && num(cost(pts, other)) - num(cost(pts, l)) < 1e-9) assert.ok(num(l.c) ** 2 + num(l.d) ** 2 <= p * p + q * q + 1e-9);
      }
    }
  for (const [a, b] of [[0, 0], [0.5, -1], [1 / 3, 0]]) {
    const n = 20000;
    const by = upTo(n).reduce((s, i) => s + ((-1 + (2 * i + 1) / n) ** 2 - a - b * (-1 + (2 * i + 1) / n)) ** 2, 0) / n;
    assert.ok(Math.abs(by - mean(a, b)) < 1e-6);
  }
});

const close = (a: number, b: number, e = 1e-8) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const maps = four.map(([a, b, c, d]) => ({ a, b, c, d }));

test("turned bases, triangles, normal matrices", () => {
  for (const m of maps) {
    const t = triangles(m);
    if (t) {
      assert.equal(t.length === 0, eigen(m).length === 0);
      for (const x of t) close(turned(m, x).c, 0);
    }
    for (const x of [17, 100]) {
      const b = turned(m, x);
      close(b.b - b.c, m.b - m.c);
      close(b.a + b.d, m.a + m.d);
    }
    // Normal means equal lengths for all v, and three directions decide this for size two.
    const same = ([[1, 0], [0, 1], [1, 1]] as P2[]).every((v) => Math.abs(Math.hypot(...sendBy(m, v)) - Math.hypot(...sendBy(flipped(m), v))) < 1e-9);
    assert.equal(normalMatrix(m), same);
    assert.equal(normalMatrix(m), m.b === m.c || (m.a === m.d && m.b === -m.c));
  }
});

test("axes, roots, polynomials and order of symmetric matrices", () => {
  const syms = forms.map(([a, b, c]) => ({ a, b, c }));
  for (const s of syms) {
    const { big, small, at } = axes(s);
    const v = sendBy(wide(s), unit(at));
    close(v[0], big * unit(at)[0]);
    close(v[1], big * unit(at)[1]);
    close(big * small, s.a * s.c - s.b * s.b);
    const sq = matrixTimes(wide(s), wide(s));
    const p = throughSym(s, (x) => x * x);
    close(p.a, sq.a);
    close(p.b, sq.b);
    close(p.c, sq.d);
    if (small < 0) continue;
    const r = root(s);
    const rr = matrixTimes(wide(r), wide(r));
    [rr.a - s.a, rr.b - s.b, rr.c - s.b, rr.d - s.c].forEach((x) => close(x, 0));
    for (const t of syms) if (axes(t).small >= 0 && below(s, t)) assert.ok(axes({ a: root(t).a - r.a, b: root(t).b - r.b, c: root(t).c - r.c }).small > -1e-7);
  }
});

test("two turns of the ball are one turn", () => {
  for (const p of [0, 1, 2] as const)
    for (const q of [0, 1, 2] as const)
      for (const a of [-180, -75, 0, 90])
        for (const b of [-90, 0, 45, 180]) {
          const M = after(turnAbout(q, b), turnAbout(p, a));
          const got = axisOf(M);
          if (!got) {
            M.forEach((r, i) => r.forEach((x, j) => close(x, i === j ? 1 : 0)));
            continue;
          }
          put3(M, got.u).forEach((x, i) => close(x, got.u[i], 1e-6));
          close(M[0][0] + M[1][1] + M[2][2], 1 + 2 * Math.cos((got.deg * Math.PI) / 180), 1e-6);
          // Turning about u by the angle, by the formula of Rodrigues.
          const [c, s] = unit(got.deg);
          const v = [0.3, -0.5, 0.8];
          const u = got.u;
          const cross = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
          const uv = u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
          put3(M, v as [number, number, number]).forEach((x, i) => close(x, c * v[i] + s * cross[i] + (1 - c) * uv * u[i], 1e-6));
        }
  assert.deepEqual(axisOf(after(turnAbout(0, 90), turnAbout(2, 90)))!.u.map((x) => Math.round(x * Math.sqrt(3))), [1, -1, 1]);
});

test("all tests for three equations, and a tent under multiplication by t", () => {
  for (const m of some(all(9, [-1, 0, 2]), 97) as number[][]) {
    const A = [m.slice(0, 3), m.slice(3, 6), m.slice(6)];
    for (const b of [[1, 0, 2], [0, 0, 0], [-1, 2, 1]]) {
      const s = system(A, b);
      assert.equal(s.tests.length, s.zero.length);
      assert.equal(s.tests.length + s.rank, 3);
      s.tests.forEach((w) => [0, 1, 2].forEach((j) => assert.equal(w.reduce((t, x, i) => t + x * A[i][j], 0) || 0, 0)));
      assert.equal(!!s.x, s.tests.every((w) => w.reduce((t, x, i) => t + x * b[i], 0) === 0));
      if (s.x) A.forEach((r, i) => close(r.reduce((t, a, j) => t + a * num(s.x![j]), 0), b[i]));
    }
  }
  const [m, h, x] = [0.4, 0.25, 0.7];
  const n = 40000;
  const grid = upTo(n).map((i) => m - h + ((2 * i + 1) * h) / n);
  const f2 = (t: number) => (1 - Math.abs(t - m) / h) / h;
  const sum = (g: (t: number) => number) => grid.reduce((s, t) => s + g(t) * f2(t), 0) * ((2 * h) / n);
  close(sum(() => 1), 1, 1e-6);
  close(sum((t) => t), tent(m, h, x).mean, 1e-6);
  close(Math.sqrt(sum((t) => (t - x) ** 2)), tent(m, h, x).off, 1e-6);
});

test("terms of a table, polar factors, and random questions", () => {
  const A = upTo(6).map((i) => upTo(6).map((j) => ((i * 7 + j * j * 3) % 5) - 1));
  const t = terms(A);
  keep(t, 6).forEach((r, i) => r.forEach((x, j) => close(x, A[i][j])));
  t.forEach((x, i) => assert.ok(!i || x.s <= t[i - 1].s));
  for (const k of [1, 3]) close(keep(t, k).flatMap((r, i) => r.map((x, j) => (x - A[i][j]) ** 2)).reduce((x, y) => x + y), t.slice(k).reduce((s, x) => s + x.s ** 2, 0));
  for (const m of maps) {
    const { P, U } = polar(m);
    const UP = matrixTimes(U, P);
    (["a", "b", "c", "d"] as const).forEach((k) => close(UP[k], m[k]));
    close(U.a * U.b + U.c * U.d, 0);
    close(U.a ** 2 + U.c ** 2, 1);
    assert.ok(axes({ a: P.a, b: P.b, c: P.d }).small > -1e-9);
    const [s1, s2] = singular(m);
    close(apart(m, U), (s1 - 1) ** 2 + (s2 - 1) ** 2);
    for (const x of [0, 40, 170, 260]) for (const s of [1, -1]) assert.ok(apart(m, { a: unit(x)[0], b: -s * unit(x)[1], c: unit(x)[1], d: s * unit(x)[0] }) > (s1 - 1) ** 2 + (s2 - 1) ** 2 - 1e-9);
  }
  const sizes = [5, 4, 3, 1, 1, 1, 1, 1];
  const mean = upTo(4000).reduce((s, i) => s + guess(sizes, 6, i + 1), 0) / 4000;
  assert.ok(mean < (1 + 3 / 2) * 5 && mean > 2);
  close(guess([5, 4, 3, 0, 0, 0], 3, 7), 0, 1e-8);
  assert.ok(guess(sizes, 2, 5) >= 3 ** 2 + 5 - 1e-9);
  const z = normalNumbers(3);
  const l = upTo(20000).map(() => z());
  close(l.reduce((s, x) => s + x, 0) / 20000, 0, 0.03);
  close(l.reduce((s, x) => s + x * x, 0) / 20000, 1, 0.05);
});

test("a table is a sum of as many products as its rank, and an operator f ⊗ w shows f(w) in every basis", () => {
  for (const C of some(all(9, [-1, 0, 2]), 37).map((l) => [0, 3, 6].map((i) => (l as number[]).slice(i, i + 3)))) {
    const parts = shortest(C);
    C.forEach((r, i) => r.forEach((x, j) => close(parts.reduce((s, { column, row }) => s + (column[i] * row[j][0]) / row[j][1], 0), x)));
    const d = C[0][0] * (C[1][1] * C[2][2] - C[1][2] * C[2][1]) - C[0][1] * (C[1][0] * C[2][2] - C[1][2] * C[2][0]) + C[0][2] * (C[1][0] * C[2][1] - C[1][1] * C[2][0]);
    assert.equal(parts.length === 3, d !== 0);
  }
  for (const [a, b, x, y, p, q, r, s] of some(all(8, [-1, 0, 1, 3]), 211) as number[][]) {
    const M = inBasis([[x * a, x * b], [y * a, y * b]], [[p, q], [r, s]]);
    assert.equal(M === null, p * s === q * r);
    if (M) close(M[0][0][0] / M[0][0][1] + M[1][1][0] / M[1][1][1], a * x + b * y);
  }
});

test("the roots add and multiply side by side", () => {
  assert.deepEqual(characteristic(sideSum(companion(0, -2), companion(0, -3))), [1, 0, -10, 0, 1]);
  for (const [b, c, e, f] of some(all(4, [-4, -1, 0, 1, 3]), 3) as number[][]) {
    const [A, B] = [companion(b, c), companion(e, f)];
    for (const how of [0, 1]) {
      const chi = characteristic(how ? side(A, B) : sideSum(A, B));
      assert.ok(chi.every(Number.isInteger));
      for (const x of roots(b, c)) for (const y of roots(e, f)) {
        const z = how ? [x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]] : [x[0] + y[0], x[1] + y[1]];
        const [re, im] = chi.reduce(([u, v], k) => [u * z[0] - v * z[1] + k, u * z[1] + v * z[0]], [0, 0]);
        assert.ok(Math.hypot(re, im) < 1e-6);
      }
    }
  }
});

test("two whole numbers have a common divisor, and a cut keeps the angles", () => {
  for (const m of upTo(12)) for (const n of upTo(12)) {
    const { d, u, v } = common(m + 1, n + 1);
    assert.equal(u * (m + 1) + v * (n + 1), d);
    assert.ok((m + 1) % d === 0 && (n + 1) % d === 0);
  }
  const t: P[] = [[-4, -3], [4, -2], [0, 3]];
  for (const l of some(all(4, [-4, -1, 0, 2, 3]), 7) as number[][]) {
    if (l[0] === l[2] && l[1] === l[3]) continue;
    const pieces = cut(t, [l[0], l[1]], [l[2], l[3]]);
    for (const p of pieces) close(angles(p.map((x) => x.at)).reduce((a, b) => a + b, 0), (p.length - 2) * 180);
    const size = (p: P[]) => Math.abs(p.reduce((s, x, i) => s + x[0] * p[(i + 1) % p.length][1] - x[1] * p[(i + 1) % p.length][0], 0)) / 2;
    close(pieces.reduce((s, p) => s + size(p.map((x) => x.at)), 0), size(t));
  }
});

test("ranks count chains, and the two tests for a square root agree", () => {
  for (const l of all(5, upTo(6)) as number[][]) {
    if (l.some((x, i) => i && x > l[i - 1])) continue;
    const c = losses(upTo(8).map((k) => left(l, k)));
    assert.deepEqual(fromLosses(c), l.filter(Boolean));
    assert.equal(pairs(l).every((p) => p.fits), oddTwice(c) === 0);
    // The square of the joined chains has the chains from which they were made.
    if (oddTwice(c) === 0) assert.deepEqual(upTo(7).map((k) => left(pairs(l).map((p) => p.long + p.short), 2 * k)), upTo(7).map((k) => left(l, k)));
  }
});

test("the six names are found, with 168 matrices, and a largest piece has a complement", () => {
  assert.deepEqual(SIX.map(many), [24, 24, 56, 42, 21, 1]);
  for (const l of all(9, [0, 1]) as number[][]) {
    const T = [0, 3, 6].map((i) => l.slice(i, i + 3));
    const names = nameOf(T);
    assert.equal(names.reduce((s, c) => s + c.length - 1, 0), 3);
    assert.deepEqual(names.at(-1), minimal(T));
    for (const v of [[1, 0, 0], [0, 1, 1], [1, 1, 1]]) if (ownPolynomial(T, v).length === minimal(T).length) assert.ok(complement(T, v));
  }
  const T = [[0, 0, 0], [1, 0, 0], [0, 0, 0]];
  assert.equal(complement(T, [0, 1, 0]), null);
  assert.ok(complement(T, [0, 0, 1]));
});

test("a triangular matrix has its blocks, whole areas a least size, and a solution its four values", () => {
  assert.deepEqual(blocks([[2, 1, 1], [0, 2, 0], [0, 0, 2]]), [{ value: 2, ranks: [3, 1, 0, 0], sizes: [2, 1] }]);
  assert.deepEqual(jordan(blocks([[1, 5, -7], [0, 1, 4], [0, 0, 3]])), [[1, 0, 0], [1, 1, 0], [0, 0, 3]]);
  assert.deepEqual(jordan(blocks([[1, 0, 0], [0, 1, 0], [0, 0, 1]])), [[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
  assert.deepEqual([[[0, -5], [1, 0]], [[-1, -3], [2, 1]], [[1, -2], [3, -1]]].map(least), [{ value: 1, sure: true }, { value: 2, sure: true }, { value: 2, sure: true }]);
  assert.deepEqual(least([[1, 2], [2, 1]]), { value: 0, sure: true });
  assert.deepEqual(least([[0, 5], [2, 0]]), { value: 2, sure: false });
  for (const [a, b, c, d, x, y] of some(all(6, [-2, 0, 1, 3]), 97) as number[][]) assert.equal(wholeArea([[a, b], [c, d]], x, y), x * (c * x + d * y) - y * (a * x + b * y) || 0);
  for (const y of some(all(4, [-3, 0, 1, 2]), 5) as number[][]) {
    const [a, b, c, d] = fourParts(y);
    [a + b + c, a - b + d, a + b - c, a - b - d].forEach((v, i) => close(v, y[i]));
  }
});
