import { test } from "node:test";
import assert from "node:assert/strict";
import { basis, cut, divides, encode, floors, inside, isPrime, killers, lattice, leaves, matrix, membership, needed, pieces, primeCount, span, value, zeros, type Mono } from "../../components/study/hands/ring-noether/ideals.ts";

test("two pairs generate the same as all, and the rows are reduced", () => {
  const box = span(9, -4);
  for (const a of box) for (const b of box) for (const u of [-3, 0, 2, 5]) for (const v of [-6, 0, 3]) {
    const { c, m, d } = lattice([[a, b], [u, v]]);
    assert.equal(c * d, d || c ? (c && d ? Math.abs(a * v - b * u) : 0) : 0);
    for (const [x, y] of [[a, b], [u, v]]) {
      if (d) assert.equal(Math.abs(y % d), 0);
      else assert.equal(y, 0);
      const rest = x - (d ? (y / d) * m : 0);
      assert.ok(c ? rest % c === 0 : rest === 0);
    }
    if (c && d) assert.ok(m >= 0 && m < c);
  }
});

test("leading coefficients agree with those found in higher degrees", () => {
  const text = (r: unknown) => JSON.stringify(r, (_, v) => (typeof v === "bigint" ? `${v}` : v));
  const lists = [[[2, 0, 0, 0], [0, 0, 1, 0]], [[6, 0, 0, 0], [4, 2, 0, 0]], [[1, 2, 0, 0], [0, 0, 3, 0]], [[3, -5, 2, 0], [7, 0, 4, 6]], [[0, 0, 0, 4], [6, 1, 0, 0]]];
  for (const l of lists) {
    const low = floors(l, 4);
    const wide = basis(l.flatMap((p) => span(26).map((k) => span(30).map((i) => BigInt(p[i - k] ?? 0)))), 30);
    assert.equal(text(low.map((r, k) => r?.[k])), text(wide.slice(0, 4).map((r, k) => r?.[k])));
  }
  assert.deepEqual(floors([[2], [0, 0, 1]], 4).map((r, k) => Number(r![k])), [2, 2, 1, 1]);
});

test("different words have different matrices", () => {
  const words = span(127, 1).map((n) => n.toString(2).slice(1));
  assert.equal(new Set(words.map((w) => matrix(w).join())).size, words.length);
  assert.deepEqual(matrix("001"), [3, 2, 1, 1]);
  assert.equal(encode("aabb", "0", "10"), "001010");
  for (const x of words.slice(0, 31)) for (const y of words.slice(0, 31)) for (let k = 0; k <= x.length; k++) {
    // u is a beginning of x, and v what is left of xy
    const [u, v] = [x.slice(0, k), x.slice(k) + y];
    if (encode("aabb", x, y) === encode("aabb", u, v)) assert.equal(encode("aaabbb", x, y), encode("aaabbb", u, v));
  }
});

test("the leaves have together the zeros of the ideal, and pieces are the smallest", () => {
  const all: Mono[] = span(27).map((i) => [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)]).filter((m) => m.some(Boolean));
  for (const a of all) for (const b of all) for (const c of all.slice(0, 9)) {
    const gens = [a, b, c];
    const good = pieces(leaves(cut(gens)));
    for (const s of span(8)) {
      const zero = (m: Mono) => m.some((v, i) => v && !((s >> i) & 1));
      assert.equal(gens.every(zero), good.some((l) => l.every(zero)));
    }
    for (const l of good) for (const k of good) assert.ok(l === k || !l.every((m) => inside(m, k)));
  }
  assert.equal(pieces(leaves(cut([[1, 1, 0], [1, 0, 1]]))).length, 2);
});

test("what kills a product, and the prime ideals among it", () => {
  const box = span(25).map((i) => [i % 5, Math.floor(i / 5)]);
  const gens = needed([[2, 0], [1, 1], [4, 4]]);
  assert.equal(gens.length, 2);
  for (const z of box) for (const m of box) assert.equal(inside(m, killers(gens, z)), inside([m[0] + z[0], m[1] + z[1]], gens));
  assert.ok(isPrime(killers(gens, [1, 0])) && !isPrime(killers(gens, [0, 0])));
  assert.ok(divides([1, 0], [2, 3]));
});

test("the line and any arrow together give the same ideal", () => {
  for (const i of span(3 ** 6)) {
    const f = span(6).map((k) => (Math.floor(i / 3 ** k) % 3) - 1);
    for (const c of span(7, -3)) {
      const m = membership(f, c);
      assert.equal(m.line && m.point, m.both);
      assert.equal(m.line, [-2, -1, 1, 2, 3].every((y) => value(f, 0, y) === 0));
    }
  }
  assert.equal(primeCount(72), 5);
});

test("the picture keeps every zero in the middle of a square", () => {
  const n = 210;
  const dark = (f: number[]) => new Set(zeros(f, 2, n, 0.03).flatMap(([x, y, l]) => span(l).map((k) => `${x + k},${y}`)));
  // Three times (u² + uv + v²) with u = x − 1/3 and v = y − 1/3: the only real zero is (1/3, 1/3).
  assert.ok(dark([1, -3, -3, 3, 3, 3]).has("122,87"));
  for (const f of [[1, -3, -3, 3, 3, 3], [0, 0, 0, 1, 1, 0], [-1, 0, 0, 1, 0, 1], [0, 1, -1, 0, 0, 0]]) {
    const seen = dark(f);
    for (const i of span(n))
      for (const j of span(n)) {
        const [x, y] = [2 * (2 * i + 1 - n), 2 * (n - 2 * j - 1)];
        if (n * n * f[0] + n * (f[1] * x + f[2] * y) + f[3] * x * x + f[4] * x * y + f[5] * y * y === 0) assert.ok(seen.has(`${i},${j}`));
      }
  }
  assert.equal(dark([1, 0, 0, 0, 0, 0]).size, 0);
  assert.equal(dark([0, 0, 0, 0, 0, 0]).size, n * n);
});
