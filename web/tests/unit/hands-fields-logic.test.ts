import assert from "node:assert/strict";
import test from "node:test";
import { common as sharedField, left, INTO, isSymmetry, exchange } from "../../components/study/hands/fld-symmetry/square.ts";
import { CASES, cases, group } from "../../components/study/hands/fld-symmetry/roots.ts";
import { partners, walk } from "../../components/study/hands/fld-symmetry/cosines.ts";
import { derivative, evaluate, roots, shared } from "../../components/study/hands/fld-embeddings/common.ts";
import { partner } from "../../components/study/hands/fld-embeddings/friend-numbers.ts";
import { images as places } from "../../components/study/hands/fld-embeddings/radical.ts";
import { at, fold, inverse as inverse3 } from "../../components/study/hands/fld-shared/cube.ts";
import { ONE, degree, image, images, inverse, minimal, poly, said, times, value, zero, type Four } from "../../components/study/hands/fld-shared/four.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) <= e * Math.max(1, Math.abs(a), Math.abs(b)), `${a} is not ${b}`);
const range = (n: number) => Array.from({ length: n }, (_, i) => i);
const some: Four[] = range(300).map((i) => [(i * 7) % 11 - 5, (i * 5) % 7 - 3, (i * 3) % 5 - 2, (i % 9) - 4]);

test("numbers with √2, √3 and √6: products, inverses, and the shortest equation", () => {
  for (const a of some) {
    const b = some[(a[0] + 5) * 3];
    near(value(times(a, b)), value(a) * value(b));
    for (const s of [[1, -1], [-1, 1], [-1, -1]]) assert.deepEqual(image(times(a, b), s), times(image(a, s), image(b, s)));
    if (!zero(a)) {
      const { top, under } = inverse(a);
      assert.deepEqual(times(a, top), [under, 0, 0, 0]);
      assert.ok(under > 0);
    }
    const f = minimal(a);
    // The equation holds exactly, and its degree is the number of independent powers.
    let v: Four = [0, 0, 0, 0];
    for (const c of [...f].reverse()) v = times(v, a).map((n, i) => n + (i ? 0 : c)) as Four;
    assert.ok(zero(v) && f.at(-1) === 1 && f.length - 1 === degree(a));
    assert.equal(degree(a), zero(a.slice(1)) ? 1 : a.slice(1).filter((n) => n).length === 1 ? 2 : 4);
    assert.equal(images(a).reduce((n, x) => n + x.by.length, 0), 4);
  }
  assert.equal(said([3, -1, 5, -7]), "3 − √2 + 5√3 − 7√6");
  assert.equal(poly([1, 0, -10, 0, 1]), "X⁴ − 10X² + 1");
  assert.equal(said([0, 0, 0, 0]), "0");
  assert.equal(poly(minimal(ONE)), "X − 1");
});

test("an equation holds for all cube roots of 2 or for none, and it folds back", () => {
  const c = Math.cbrt(2);
  for (const i of range(400)) {
    const f = range(6).map((k) => ((i * (k + 3) * 5) % 9) - 4);
    const r = fold(f);
    for (const k of range(3)) {
      // The value of f itself, by Horner's rule with complex numbers.
      const [u, v] = [c * Math.cos((2 * Math.PI * k) / 3), c * Math.sin((2 * Math.PI * k) / 3)];
      const [x, y] = [...f].reverse().reduce(([x, y], n) => [x * u - y * v + n, x * v + y * u], [0, 0]);
      const p = at(r, k);
      near(p[0], x);
      near(p[1], y);
      assert.equal(Math.hypot(x, y) < 1e-9, r.every((n) => !n));
    }
    if (r.some((n) => n)) {
      const { top, under } = inverse3(r);
      assert.deepEqual(fold(range(5).map((k) => range(3).reduce((s, j) => s + (r[j] ?? 0) * (top[k - j] ?? 0), 0))), [under, 0, 0]);
    }
  }
});

test("what f shares with its derivative: f has a square factor exactly if it is not constant", () => {
  for (const p of [2, 3]) {
    const monic = (d: number) => range(p ** d).map((i) => [...range(d).map((k) => Math.floor(i / p ** k) % p), 1]);
    const mul = (f: number[], g: number[]) => f.reduce((o, a, i) => g.reduce((q, b, j) => ((q[i + j] = ((q[i + j] ?? 0) + a * b) % p), q), o), [] as number[]);
    const squares = new Set([1, 2].flatMap((d) => monic(d).flatMap((g) => monic(4 - 2 * d).map((h) => mul(mul(g, g), h).join()))));
    for (const f of monic(4)) {
      const h = shared(f, p);
      assert.equal(h.length > 1, squares.has(f.join()), `${f} modulo ${p}`);
      const direct = range(p).filter((x) => evaluate(f, x, p) === 0 && evaluate(derivative(f, p), x, p) === 0);
      assert.deepEqual(roots(h, p).found, direct);
    }
  }
  assert.deepEqual(shared([1, 0, 2, 0, 1], 0), [1, 0, 1]);
  assert.deepEqual(roots(shared([12, -8, -1, 1], 0), 0), { found: [2], all: true });
  assert.deepEqual(roots(shared([1, -4, 6, -4, 1], 0), 0), { found: [1], all: true });
  // Two different square roots of 3, each taken twice: no whole number.
  assert.deepEqual(roots(shared([9, 0, -6, 0, 1], 0), 0), { found: [], all: false });
  // Largest coefficients stay exact.
  assert.equal(shared([-11, 12, -12, 11, 1], 0).length, 1);
});

test("the friend's numbers: two have the square −1, or none", () => {
  for (let b = -5; b <= 5; b++)
    for (let c = -5; c <= 9; c++) {
      const x = partner({ b, c });
      assert.equal(!!x, b * b < 4 * c);
      if (!x) continue;
      // (p + qy)² with y² = −by − c
      near(x.p * x.p - c * x.q * x.q, -1);
      near(2 * x.p * x.q - b * x.q * x.q, 0);
    }
});

test("places of the field of the n-th root of 2: only a root and its negative come together", () => {
  for (let n = 2; n <= 8; n++) {
    const all = range(n).map((k) => places(n, k));
    all.forEach((p, k) => assert.ok(p.includes(k) && p.every((j) => all[j].join() === p.join())));
    assert.equal(new Set(all.map(String)).size, n % 2 ? n : n / 2);
  }
});

test("doubling the angle: back to the beginning exactly for odd n, and up to 16 parts through all roots", () => {
  for (let n = 3; n <= 16; n++) {
    const { seen, back } = walk(n);
    let x = 2 * Math.cos((2 * Math.PI) / n);
    for (const k of seen) {
      near(x, 2 * Math.cos((2 * Math.PI * k) / n), 1e-5);
      x = x * x - 2;
    }
    near(x, 2 * Math.cos((2 * Math.PI * back) / n), 1e-5);
    assert.equal(back === 1, n % 2 === 1);
    if (n % 2) assert.deepEqual([...seen].sort((a, b) => a - b), partners(n));
    else assert.ok(!partners(n).includes(seen[1]));
  }
});

test("pairs of roots: the cases are the orbits, and one equation for each case tells them apart", () => {
  assert.deepEqual(CASES.map((c) => group(c.steps).length), [2, 6, 3, 8, 4]);
  for (const c of CASES) {
    const { of, count } = cases(c);
    assert.equal(count, c.laws.length);
    const n = c.at.length;
    for (const s of range(n))
      for (const t of range(n)) {
        const holds = c.laws.flatMap((l, i) => (l.holds(s, t) ? [i] : []));
        assert.equal(holds.length, 1, `${c.name} ${s} ${t}`);
        for (const u of range(n)) for (const v of range(n)) assert.equal(of[s][t] === of[u][v], c.laws[holds[0]].holds(u, v));
        // The equation itself, with numbers.
        const [[a, b], [x, y]] = [c.at[s], c.at[t]];
        const [st, ss, tt] = [[a * x - b * y, a * y + b * x], [a * a - b * b, 2 * a * b], [x * x - y * y, 2 * x * y]];
        const says = c.laws[holds[0]].says;
        const off = says === "t = s" ? [x - a, y - b] : says === "t = −s" ? [x + a, y + b] : says === "t² + st + s² = 0" ? [0, 1].map((i) => ss[i] + st[i] + tt[i]) : says === "t = s² − 2" ? [x - ss[0] + 2, y - ss[1]] : says === "t = −s − (s² − 2)" ? [x + a + ss[0] - 2, y + b + ss[1]] : says === "t² = −s²" ? [0, 1].map((i) => ss[i] + tt[i]) : says === "st = 1" ? [st[0] - 1, st[1]] : says === "st = −1" ? [st[0] + 1, st[1]] : [1, 1];
        assert.ok(Math.hypot(...off) < 1e-9, `${c.name}: ${says}`);
      }
  }
});

test("the eight symmetries of the square, and what a larger base leaves", () => {
  const all = group([[1, 0, 2, 3], [1, 2, 3, 0]]);
  assert.equal(all.length, 24);
  assert.deepEqual(all.filter(isSymmetry).map(String).sort(), group(CASES[3].steps).map(String).sort());
  assert.deepEqual(exchange([1, 0, 2, 3], 2, 0), [1, 2, 0, 3]);
  const with_ = (...names: string[]) => INTO.map((x) => names.includes(x.name));
  const count = (...names: string[]) => left(with_(...names)).filter(Boolean).length;
  const field = (...names: string[]) => sharedField(left(with_(...names)));
  assert.deepEqual([count(), count("√3"), count("√6"), count("√3", "√6"), count("√2"), count("i"), count("c"), count("ic"), count("all real numbers"), count("all real numbers", "i")], [8, 8, 8, 4, 4, 4, 2, 2, 2, 1]);
  assert.deepEqual([field("√3", "√6"), field("all real numbers"), field("ic", "√3"), field("c", "ic"), field("i", "√2"), field("√6", "i")], ["ℚ(√2)", "ℚ(c)", "ℚ(ic)", "L itself", "ℚ(√2, i)", "ℚ(i)"]);
  // Whatever one chooses, the common part has a name.
  for (const i of range(2 ** INTO.length)) assert.ok(sharedField(left(INTO.map((_, k) => !!((i >> k) & 1)))));
});
