import assert from "node:assert/strict";
import test from "node:test";
import { books, euclid, gcd, mod, pay, solutions, solve, splittings, squares, upTo, whole } from "../../components/study/hands/nt-division/whole.ts";
import { divide, period, roots, second, square, start, table } from "../../components/study/hands/nt-digits/digits.ts";
import { NUMBERS, ONE as UNIT, between, convergents, digits, near, sqrt } from "../../components/study/hands/nt-approx/number.ts";
import { exponents, lever, times } from "../../components/study/hands/nt-places/sizes.ts";
import { clear, cube, cubic, isWhole, missing, moves, powers, thirdWhole } from "../../components/study/hands/nt-whole/field.ts";
import { choose, factor, ideal, isPrime, modulo, primes, size, smallPair, times as product, values, ways, type Z } from "../../components/study/hands/nt-whole/prime.ts";
import { classes, climb, descend, fails, four, halfFails, isSquareMod, quartic, reach, reason, represent, squareAt, symbol } from "../../components/study/hands/nt-quadratic/symbol.ts";
import { NONE, ONE, add, apply, bent, ceva, fixed, lowest, mul, num, prism, q, reaches, slope, strings, sub, through, water, zero, type Pt } from "../../components/study/hands/geo-affine/exact.ts";
import { EVENINGS, PLAYERS, goes, meets, together, voyages } from "../../components/study/hands/geo-affine/flats.ts";
import { between as inHull, cross, differences, hull, inPolygon, nearest, runs, weights } from "../../components/study/hands/geo-between/convex.ts";
import { TABLES, common, without } from "../../components/study/hands/geo-infinity/lines.ts";
import * as photos from "../../components/study/hands/geo-infinity/picture.ts";
import * as plane from "../../components/study/hands/geo-moves/moves.ts";
import { SOLIDS, kept as keeps, middles, poles, room } from "../../components/study/hands/geo-moves/solids.ts";
import * as glass from "../../components/study/hands/geo-projective/glass.ts";
import { CARDS, order, overlay, sums } from "../../components/study/hands/geo-projective/decks.ts";

const pairs = (n: number) => upTo(n).flatMap((a) => upTo(n).map((b) => [a + 1, b + 1]));
/** a/b in lowest terms. */
const low = (a: number, b: number) => [a / gcd(a, b), b / gcd(a, b)];

test("two numbers: the divisions, the books, the squares, and what is reached", () => {
  for (const [a, b] of pairs(24)) {
    const d = Math.max(...upTo(25).slice(1).filter((t) => a % t === 0 && b % t === 0));
    assert.equal(gcd(a, b), d);
    const lines = books(a, b);
    assert.ok(lines.every((l) => l.n === l.x * a + l.y * b));
    assert.deepEqual([lines.at(-2)!.n, lines.at(-1)!.n], [d, 0]);
    const cut = squares(a, b);
    assert.equal(cut.reduce((s, q) => s + q.side ** 2, 0), a * b);
    assert.equal(cut.at(-1)!.side, d);
    assert.deepEqual(euclid(a, b).map((s) => s.q).filter(Boolean), [...new Set(cut.map((c) => c.at))].map((i) => cut.filter((c) => c.at === i).length));
    for (const c of [-7, 0, 5, 12]) {
      const s = solve(a, b, c);
      assert.equal(!!s, c % d === 0);
      if (s) assert.ok(s.x * a + s.y * b === c && s.x >= 0 && s.x < b / d && s.step.x * a + s.step.y * b === 0 && gcd(s.step.x, s.step.y) === 1);
    }
  }
});

test("coins: exactly one of two partners can be paid, and the partner is paid as the tool says", () => {
  for (const [a, b] of pairs(9).filter(([a, b]) => gcd(a, b) === 1)) {
    const top = a * b - a - b;
    for (let n = -3; n <= top + 12; n++) {
      const all = upTo(80).some((x) => n - x * a >= 0 && (n - x * a) % b === 0);
      assert.equal(!!pay(a, b, n), all);
      assert.notEqual(!!pay(a, b, n), !!pay(a, b, top - n));
      if (n >= 0 && !all) {
        const s = solve(a, b, n)!;
        assert.ok(s.y < 0 && (b - 1 - s.x) * a + (-s.y - 1) * b === top - n);
      }
    }
  }
});

test("clocks: the points that are reached, how often, and two remainders at once", () => {
  for (const m of upTo(19).slice(1)) for (const c of upTo(m)) for (const b of upTo(m)) assert.equal(solutions(c, b, m).length, b % gcd(c, m) ? 0 : gcd(c, m));
  for (const [m, n] of pairs(7)) {
    const d = gcd(m, n);
    const places = new Set(upTo(m * n).map((x) => `${x % m} ${x % n}`));
    assert.equal(places.size, (m * n) / d);
    for (const a of upTo(m)) for (const b of upTo(n)) assert.equal(places.has(`${a} ${b}`), mod(a - b, d) === 0);
  }
});

test("small worlds: every splitting is one, and the least numbers with two are as the tool names them", () => {
  // The same numbers as LEAST in small-world.tsx.
  const LEAST: Record<number, number | null> = { 1: null, 2: null, 3: 100, 4: 441, 5: 336, 6: 3025, 7: 792, 8: 1089 };
  for (const m of upTo(9).slice(1)) {
    const least = LEAST[m];
    for (let n = 1 + m; n <= (least ?? 1200); n += m) {
      const all = splittings(n, m);
      assert.ok(all.every((s) => s.reduce((x, y) => x * y, 1) === n && s.every((d) => d % m === 1 % m && whole(d, m))));
      assert.equal(all.length, n === least ? 2 : 1, `${n} in the world of ${m}`);
    }
    if (least) assert.ok(splittings(least, 1)[0].every((p) => p % m !== 1));
  }
});

test("a sheet: the table of p and q, the second name, and the digits backwards", () => {
  for (const [a, b] of pairs(40).filter(([a, b]) => a >= b)) {
    const d = euclid(a, b).map((s) => s.q);
    const [p, q] = low(a, b);
    assert.deepEqual(table(d).at(-1), { p, q });
    assert.deepEqual(table(second(d)).at(-1), { p, q });
    assert.equal(table([...d].reverse()).at(-1)!.p, p);
    // The fraction before the last solves the equation, once with each sign.
    const signs = [d, second(d)].map((x) => table(x).at(-2) ?? { p: 1, q: 0 }).map((n) => p * n.q - n.p * q);
    assert.deepEqual(signs.sort(), [-1, 1]);
    // Coverings of a strip by coloured squares and dominoes, counted one by one from the left.
    const ways = (i: number): number => (i > d.length ? 0 : i === d.length ? 1 : d[i] * ways(i + 1) + ways(i + 2));
    assert.equal(ways(0), p);
  }
});

test("digits to the left: they solve the equation, there is one way, and the period is right", () => {
  for (const g of upTo(13).slice(2)) for (const c of upTo(13).slice(1)) for (const b of [-20, -7, -1, 0, 1, 5, 12]) {
    if (gcd(c, g) > 1) {
      if (Math.abs(gcd(b, c)) === 1) assert.ok(!upTo(g ** 2).some((x) => mod(c * x - b, g ** 2) === 0) || gcd(c, g) === 1);
      continue;
    }
    const { digits: d, x } = divide(c, b, g, 60);
    assert.equal((BigInt(c) * x - BigInt(b)) % BigInt(g) ** 60n, 0n);
    const small = upTo(g ** 2).filter((y) => mod(c * y - b, g ** 2) === 0);
    assert.deepEqual(small, [d[0] + g * d[1]]);
    const { start: s, length: l } = period(d)!;
    // The number that the digits stand for, with the period summed as a geometric series, is b/c.
    const part = (from: number, to: number) => d.slice(from, to).reduce((v, t, i) => v + BigInt(t) * BigInt(g) ** BigInt(i), 0n);
    const one = 1n - BigInt(g) ** BigInt(l);
    assert.equal(BigInt(c) * (part(0, s) * one + BigInt(g) ** BigInt(s) * part(s, s + l)), BigInt(b) * one);
  }
});

test("square roots at a prime: the shoots, the squares, and how many digits of a start are right", () => {
  for (const p of [2, 3, 5]) for (let c = -40; c <= 40; c++) {
    const t = roots(c, p, 5);
    t.forEach((l, i) => assert.deepEqual(l.map((s) => s.r).sort((x, y) => x - y), upTo(p ** (i + 1)).filter((x) => mod(x * x - c, p ** (i + 1)) === 0)));
    // No square: some power has no root. A square: every power has one, as far as we look.
    const far = roots(c, p, 9);
    assert.equal(far.every((l) => l.length > 0), square(c, p), `${c} at ${p}`);
    if (p === 2 && mod(c, 8) === 1) assert.ok(t.slice(2).every((l) => l.length === 4 && l.filter((s) => s.lives).length === 2));
    if (p > 2 && c % p) assert.ok(t.every((l) => l.every((s) => s.lives)));
    for (let a = -40; a <= 40; a++) {
      const s = start(a, c, p);
      if (!s.good || s.m === Infinity) continue;
      // Some root modulo a high power agrees with a in exactly m − s digits, and none in more.
      const n = p === 2 ? 14 : 8;
      if (p < 5 && a % 9 === 1) {
        const agree = upTo(p ** n).filter((x) => mod(x * x - c, p ** n) === 0).map((x) => upTo(n).findIndex((i) => mod(x - a, p ** (i + 1)) !== 0));
        assert.equal(Math.max(...agree), s.right);
      }
    }
  }
});

test("numbers with names: the digits, the errors, and the records are the convergents", () => {
  assert.deepEqual(digits(NUMBERS[0].v, 12), [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1]);
  assert.deepEqual(digits(NUMBERS[1].v, 11), [2, 1, 2, 1, 1, 4, 1, 1, 6, 1, 1]);
  assert.deepEqual(digits(NUMBERS[2].v, 11), Array(11).fill(1));
  assert.deepEqual(digits(NUMBERS[3].v, 7), [0, 1, 1, 2, 2, 3, 1]);
  const free = upTo(100).filter((n) => !Number.isInteger(Math.sqrt(n)));
  for (const v of [...NUMBERS.map((x) => x.v), ...free.map(sqrt)]) {
    const [c, d, x] = [convergents(v, 11), digits(v, 11), Number(v) / Number(UNIT)];
    c.slice(0, 9).forEach(({ p, q }, k) => {
      const error = Number(BigInt(q) * v - BigInt(p) * UNIT) / Number(UNIT) / q;
      assert.equal(error > 0, k % 2 === 0);
      assert.ok(Math.abs(error) < 1 / (d[k + 1] * q * q) && Math.abs(error) > 1 / ((d[k + 1] + 2) * q * q));
    });
    const all = upTo(120).map((i) => near(v, i + 1));
    const records = upTo(120).filter((i) => all.slice(0, i).every((e) => e.d > all[i].d)).map((i) => i + 1);
    assert.deepEqual(records, [...new Set(c.map((e) => e.q))].filter((q) => q <= 120));
    for (const { p, q } of c.slice(1).filter((e) => e.q <= 120)) assert.equal(near(v, q).p, p);
    for (const n of [1, 2, 3, 4]) {
      const [lo, hi] = between(d.slice(0, n));
      assert.ok(lo < x && x < hi);
    }
  }
});

test("sizes: they balance, and the lever does what the table says", () => {
  for (const [a, b] of pairs(30)) {
    const [p, q] = low(a, b);
    assert.equal(exponents(a, b).reduce((x, e) => x * e.p ** e.v, 1).toFixed(9), (p / q).toFixed(9));
  }
  for (const e of [[4, 0, -1, 0], [1, 1, -1, -1], [6, -6, 2, 0], [0, 0, 0, 0], [-3, 0, 0, 2]]) for (const n of [1, 2, 5, 12]) {
    const { a, b, rest } = lever(e, n);
    assert.equal(a + rest, b);
    [2, 3, 5, 7].forEach((p, i) => {
      if (e[i] > 0) assert.equal(times(a, p) - times(b, p), e[i] * n);
      if (e[i] < 0) assert.equal(times(rest, p) - times(b, p), -e[i] * n);
    });
  }
});

test("whole numbers of fields of degree two and three", () => {
  for (const d of [-5, -3, -1, 2, 3, 5, 13]) for (const a of [-3, -1, 0, 1, 2, 5]) for (const b of [1, 2, 3]) for (const c of [1, 2, 3, 4]) {
    const list = powers(a, b, c, d, 6);
    if (d > 0) for (const r of list) {
      const [u, v] = [1, -1].map((s) => (a + s * b * Math.sqrt(d)) / c);
      assert.ok(Math.abs(num(r.x) + num(r.y) * u - u ** r.k) < 1e-6 * (1 + Math.abs(u) ** r.k));
      assert.ok(Math.abs(num(r.sum) - u ** r.k - v ** r.k) < 1e-6 * (1 + Math.abs(u) ** r.k + Math.abs(v) ** r.k));
    }
    // whole exactly if no power needs a denominator, and then no sum has one
    assert.equal(isWhole(a, b, c, d), list.every((r) => r.den === 1n));
    if (!isWhole(a, b, c, d)) assert.ok(powers(a, b, c, d, 12).some((r) => r.sum.d > 1n));
    assert.ok(isWhole(a * clear(a, b, c, d), b * clear(a, b, c, d), c, d));
  }
  for (const d of [-1, 2, 3, 10]) for (const a of [-3, -2, 0, 1, 2]) for (const b of [-3, 0, 1, 2]) {
    const m = moves(a, b, d);
    const images = new Set(upTo(161).flatMap((i) => upTo(161).map((j) => [i - 80, j - 80])).map(([x, y]) => `${a * x + d * b * y} ${b * x + a * y}`));
    for (const x of [-2, -1, 0, 1, 2, 3]) for (const y of [-2, 0, 1, 2]) assert.equal(m.reached(x, y), images.has(`${x} ${y}`), `${a} ${b} ${d}: ${x} ${y}`);
    if (m.inverse) {
      assert.deepEqual([a * m.inverse.a + d * b * m.inverse.b, a * m.inverse.b + b * m.inverse.a].map((v) => v + 0), [m.inverse.m, 0]);
      assert.equal(upTo(200).find((n) => n > 0 && m.reached(n, 0)), m.inverse.m);
    } else assert.ok(!a && !b);
  }
  const t = Math.cbrt(2);
  for (const a of [-2, 0, 1, 3]) for (const b of [-3, 0, 1, 2]) for (const c of [-1, 0, 1, 3]) {
    const r = cube(a, b, c);
    const [u, v] = r.images;
    assert.ok(Math.abs(u[0] * (v[0] ** 2 + v[1] ** 2) - r.N) < 1e-6);
    if (r.inverse) assert.ok(Math.abs(((r.inverse.of[0] + r.inverse.of[1] * t + r.inverse.of[2] * t * t) / r.inverse.m) * u[0] - 1) < 1e-6 && r.inverse.m > 0);
    else assert.ok(!a && !b && !c);
  }
});

test("polynomials of degree three: discriminant, roots, and what is missing", () => {
  for (let p = -12; p <= 12; p++) for (let s = -12; s <= 12; s++) {
    const c = cubic(p, s);
    const sq = (i: number, j: number) => {
      const [x, y] = [c.roots[i][0] - c.roots[j][0], c.roots[i][1] - c.roots[j][1]];
      return [x * x - y * y, 2 * x * y];
    };
    const prod = [sq(0, 1), sq(0, 2), sq(1, 2)].reduce(([a, b], [x, y]) => [a * x - b * y, a * y + b * x], [1, 0]);
    assert.ok(Math.abs(prod[0] - c.disc) < 1e-3 && Math.abs(prod[1]) < 1e-3, `${p} ${s}`);
    if (c.disc) assert.equal(c.factors.reduce((v, f) => v * f.p ** f.e, 1), Math.abs(c.disc));
    assert.deepEqual(c.rational, upTo(401).map((x) => x - 200).filter((x) => x ** 3 + p * x + s === 0));
    for (const l of [2, 3, 5]) {
      const all = upTo(l ** 3).slice(1).map((n) => [n % l, Math.floor(n / l) % l, Math.floor(n / l / l)]).filter(([x, y, z]) => thirdWhole(x, y, z, l, p, s));
      const found = missing(l, p, s);
      assert.equal(!!found, all.length > 0);
      if (all.length && !c.rational.length) assert.ok(c.disc % (l * l) === 0);
    }
  }
  // (1 + θ + θ²) / 3 for the third root of 10
  assert.ok(thirdWhole(1, 1, 1, 3, 0, -10) && !thirdWhole(1, 1, 0, 2, 0, -10));
});

test("Gaussian numbers, small pairs, and primes in other fields", () => {
  for (const [a, b] of pairs(14)) for (const z of [[a, b], [-a, 0], [b, -a]] as Z[]) {
    const f = factor(z);
    assert.equal(size(f.unit), 1);
    assert.deepEqual(f.primes.reduce((w, { z, e }) => upTo(e).reduce((w) => product(w, z), w), f.unit).map((v) => v + 0), z.map((v) => v + 0));
    for (const { z: w } of f.primes) assert.ok(isPrime(size(w)) || (w[1] === 0 && w[0] % 4 === 3 && isPrime(w[0])));
  }
  for (const list of [[5], [5, 13], [5, 13, 17], [13, 17, 29], [37, 41, 5]]) {
    const n = list.reduce((a, b) => a * b, 1);
    const got = upTo(2 ** list.length).map((k) => choose(list, list.map((_, i) => !!((k >> i) & 1))).map(Math.abs).sort((x, y) => y - x).join());
    assert.deepEqual([...new Set(got)].sort(), ways(n).map(String).sort());
    assert.equal(ways(n).length, 2 ** (list.length - 1));
  }
  for (const p of primes(110)) {
    const r = smallPair(p);
    assert.equal(r.a === null, p % 4 === 3);
    if (r.pairs) {
      const [[u, v], [x, y]] = r.pairs;
      assert.equal(size([u - x, v - y]), p);
    } else assert.equal(p % 4, 3);
    // the ideals of √-5: all their numbers near 0 are combinations of the two, and the norm p occurs exactly for x² + 5y²
    for (const s of values(p)) {
      const [u, v] = ideal(p, s);
      assert.equal(Math.abs(u[0] * v[1] - u[1] * v[0]), p);
      assert.ok([u, v].every(([a, b]) => mod(a + b * s, p) === 0));
      const N = u[0] ** 2 + 5 * u[1] ** 2;
      assert.ok(N === p || N === 2 * p);
      assert.equal(N === p, upTo(12).some((y) => Number.isInteger(Math.sqrt(p - 5 * y * y))));
      assert.equal(N === p, u[0] * v[0] + 5 * u[1] * v[1] === 0);
    }
    for (const [t, s] of [[-1, -1], [-3, -1], [1, 1], [4, 7]]) {
      const b = modulo(p, t, s);
      assert.equal(b.reduce((n, x) => n + x.e * x.f, 0), 3);
      // the product of the linear factors and the polynomial have the same values where the rest is constant
      const lin = b.filter((x) => x.r !== undefined);
      if (lin.reduce((n, x) => n + x.e, 0) === 3) for (const x of upTo(p)) assert.equal(mod(x ** 3 + t * x + s, p), lin.reduce((v, q) => upTo(q.e).reduce((v) => mod(v * (x - q.r!), p), v), 1));
    }
    assert.ok(p === 3 || [1, 3].includes(modulo(p, -3, -1).length));
  }
});

test("the sign at a place, against all remainders and all products", () => {
  const some = [-30, -21, -10, -7, -6, -5, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11, 15, 17, 34];
  /** A solution modulo m in which p does not divide all three. For numbers without square factors this decides, with m = 32, 9, 25, 49. */
  const brute = (a: number, b: number, p: number, m: number) => {
    const sq = new Map<number, boolean>();
    for (const z of upTo(m)) sq.set((z * z) % m, (sq.get((z * z) % m) ?? false) || z % p > 0);
    for (const x of upTo(m)) for (const y of upTo(m)) {
      const s = sq.get(mod(a * x * x + b * y * y, m));
      if (s !== undefined && (s || x % p || y % p)) return 1;
    }
    return -1;
  };
  for (const a of some) for (const b of some) {
    for (const [p, m] of [[2, 32], [3, 9], [5, 25], [7, 49]]) assert.equal(symbol(a, b, p), brute(a, b, p, m), `${a} ${b} ${p}`);
    assert.equal(fails(a, b).length % 2, 0);
    for (const v of [0, 2, 3, 5]) {
      const r = reach(a, b, v);
      assert.equal(!!r, symbol(a, b, v) > 0, `reach ${a} ${b} ${v}`);
    }
    const w = descend(a, b);
    assert.equal(w.end === "square", fails(a, b).length === 0);
    if (w.end === "square") {
      const up = climb(w.steps);
      w.steps.forEach((s, i) => assert.ok(up[i].z ** 2 === s.a * up[i].x ** 2 + s.b * up[i].y ** 2 && (up[i].y || up[i].x) && Number.isSafeInteger(up[i].z ** 2)));
    }
  }
  for (const v of [2, 3, 5, 7, 13]) {
    const c = classes(v);
    for (const a of c) assert.equal(c.filter((b) => symbol(a, b, v) > 0).length, squareAt(a, v) ? c.length : c.length / 2);
    for (const a of c) for (const b of c) assert.equal(!!reach(a, b, v), symbol(a, b, v) > 0, `${v} ${a} ${b}`);
  }
  for (const c of [1, 2, 3, 5, 7, 11, 21]) for (const d of [1, 3, 7, 14, 21, -2]) {
    const bad = [0, 2, 3, 5, 7, 11].filter((v) => !four([1, 1, c, d], v));
    let found = false;
    for (let x = 0; x < 30 && !found; x++) for (let y = 0; y <= x && !found; y++) for (let w = 0; w < 14 && !found; w++) {
      const z = (x * x + y * y - d * w * w) / c;
      found = z >= 0 && Number.isInteger(Math.sqrt(z)) && !!(x || y || w || z);
    }
    assert.equal(found, bad.length === 0, `${c} ${d}: ${bad}`);
    for (const t of [1, 2, 5, 10, 13]) {
      const [p, q] = [halfFails(1, 1, t), halfFails(c, d, t)];
      assert.ok(p.length % 2 === 0 && q.length % 2 === 0);
      for (const [a, b, f] of [[1, 1, p], [c, d, q]] as [number, number, number[]][]) if (b > 0) assert.equal(!!represent(a, b, t), f.length === 0, `${a} ${b} ${t}`);
    }
  }
});

test("the equation 2y² = x⁴ - 17z⁴ at one place", () => {
  for (const p of primes(47).slice(1)) {
    const y = quartic(p);
    assert.ok(y.length > 0);
    // the sign of 17 with each y that occurs
    for (const w of y) if (w) assert.equal(symbol(w, 17, p), p === 17 ? -1 : 1);
    if (y.includes(0)) assert.ok(p !== 17 && isSquareMod(17, p));
    const r = reason(p);
    if (r.why === "two") assert.equal((r.root * r.root) % p, 2 % p);
    else if (r.why === "fourth") assert.equal(mod(r.x ** 4 - 17, p), 0);
    else assert.equal(mod(2 * r.sol!.y ** 2 - r.sol!.x ** 4 + 17, p), 0);
  }
});

const span = (a: number, b: number) => upTo(b - a + 1).map((i) => a + i);

test("three points on the sides of a triangle: the lines, their common points and the areas", () => {
  const T: Pt[] = [[0, 0], [1, 0], [0, 1]];
  const at = (m: readonly number[]) => {
    const s = m[0] + m[1] + m[2];
    return s ? ([m[1] / s, m[2] / s] as Pt) : null;
  };
  const on = (from: Pt, to: Pt, t: number): Pt => [from[0] + t * (to[0] - from[0]), from[1] + t * (to[1] - from[1])];
  const line = (a: Pt, b: Pt) => [b[1] - a[1], a[0] - b[0], a[0] * b[1] - a[1] * b[0]];
  for (const i of span(-4, 10)) for (const j of span(-4, 10)) for (const k of span(-4, 10)) {
    const t = [i, j, k].map((x) => q(x, 6)) as [typeof ONE, typeof ONE, typeof ONE];
    const c = ceva(t);
    assert.equal(c === null, [i, j, k].some((x) => x === 0 || x === 6));
    if (!c) continue;
    const [D, E, F] = [on(T[1], T[2], i / 6), on(T[2], T[0], j / 6), on(T[0], T[1], k / 6)];
    const L = [line(T[0], D), line(T[1], E), line(T[2], F)];
    const det = L[0][0] * (L[1][1] * L[2][2] - L[1][2] * L[2][1]) - L[0][1] * (L[1][0] * L[2][2] - L[1][2] * L[2][0]) + L[0][2] * (L[1][0] * L[2][1] - L[1][1] * L[2][0]);
    const side = (a: number[], b: number[]) => a[0] * b[1] - a[1] * b[0];
    assert.equal(c.does === "miss", Math.abs(det) > 1e-9);
    if (c.does === "parallel") assert.ok(Math.abs(side(L[0], L[1])) < 1e-9 && Math.abs(side(L[1], L[2])) < 1e-9);
    const meet = [[0, 1], [1, 2], [2, 0]].map(([a, b], n) => {
      const p = at(c.corners[n]);
      assert.equal(p === null, Math.abs(side(L[a], L[b])) < 1e-9);
      if (p) for (const l of [L[a], L[b]]) assert.ok(Math.abs(l[0] * p[0] + l[1] * p[1] - l[2]) < 1e-9);
      return p;
    });
    if (c.fits) assert.equal(ceva([t[0], t[1], c.fits])?.does ?? "corner", c.sum ? "meet" : "parallel");
    if (c.inside) assert.ok(Math.abs(num(c.area!) - Math.abs(cross(meet[0]!, meet[1]!, meet[2]!))) < 1e-9);
  }
});

test("a waterline: heights, places on the sides, and the product -1", () => {
  const T: [Pt, Pt, Pt] = [[0, 4], [-3, -2], [4, -1]];
  for (const u of [[-4, 0], [-4, -2], [0, 4], [-1, 3]] as Pt[]) for (const x of span(-5, 5)) for (const y of span(-5, 5)) {
    if (x === u[0] && y === u[1]) continue;
    const w = water(T, u, [x, y]);
    const on = (i: number, t: { n: bigint; d: bigint }) => [0, 1].map((k) => T[(i + 1) % 3][k] + num(t) * (T[(i + 2) % 3][k] - T[(i + 1) % 3][k])) as Pt;
    w.at.forEach((t, i) => t && assert.ok(Math.abs(cross(u, [x, y], on(i, t))) < 1e-9));
    if (w.corner < 0) {
      assert.ok(w.crossed === 0 || w.crossed === 2);
      if (w.at.every(Boolean)) assert.ok(Math.abs(w.at.reduce((p, t) => p * (num(t!) / (1 - num(t!))), 1) + 1) < 1e-9);
    }
  }
});

test("affine maps: the three images, and the fixed points", () => {
  const L = [-2, 0, 1, 2, 4];
  for (const a of [[0, 0], [1, 2], [-2, 0]] as Pt[]) for (const x of L) for (const y of L) for (const z of L) for (const w of L) {
    const f = through(a, [x, y], [z, w], 2, 2);
    assert.deepEqual([[0, 0], [2, 0], [0, 2]].map(([u, v]) => apply(f, q(u), q(v)).map(num)), [a, [x, y], [z, w]]);
    const r = fixed(f);
    const stays = (u: typeof ONE, v: typeof ONE) => apply(f, u, v).every((s, i) => zero(sub(s, [u, v][i])));
    const found = span(-6, 6).flatMap((u) => span(-6, 6).filter((v) => stays(q(u, 2), q(v, 2))));
    if (r.kind === "one") assert.ok(stays(...r.p) && found.length <= 1);
    if (r.kind === "none") assert.equal(found.length, 0);
    if (r.kind === "all") assert.equal(found.length, 169);
    if (r.kind === "line") for (const s of [0, 1, -3]) assert.ok(stays(add(r.p[0], mul(q(s), r.v[0])), add(r.p[1], mul(q(s), r.v[1]))) && (!zero(r.v[0]) || !zero(r.v[1])));
  }
});

test("two fences: if two of the three strings are parallel, all are", () => {
  const P = pairs(4) as Pt[];
  for (const t of [q(-1), q(1, 2), q(2)]) for (const b of P.filter((p) => p[0] !== 1 || p[1] !== 1)) for (const a2 of P) for (const b2 of P) {
    const r = strings([1, 1], b, a2, b2, t);
    const dep = (i: number, j: number) => zero(sub(mul(r.strings[i][0], r.strings[j][1]), mul(r.strings[i][1], r.strings[j][0])));
    assert.deepEqual([dep(0, 1), dep(1, 2), dep(0, 2)], [r.parallel, r.parallel, r.parallel]);
  }
});

test("bent lines: slopes, parallels, and when the figure closes", () => {
  const P = span(-3, 3).flatMap((x) => span(-2, 2).map((y): Pt => [x, y]));
  for (const a of P) for (const b of P) if (a[1] !== b[1]) {
    const [A, B] = [a, b].map((p) => p.map((x) => q(x)) as [typeof ONE, typeof ONE]);
    const m = slope(A, B);
    assert.deepEqual(m, slope(B, A));
    assert.deepEqual(reaches(A, m, B[1]), B[0]);
    if (m) {
      const [l, o, r] = bent(A, m, 6);
      for (const [x, y] of [a, b]) assert.ok(Math.abs(cross(...((x <= 0 ? [l, o] : [o, r]) as [Pt, Pt]), [x, y])) < 1e-9);
    }
  }
  const page = prism([-4, 0], [-2, 1], [-3, 2], 1);
  assert.deepEqual([page.images.map((p) => num(p[0])), num(page.sides[2]!), num(page.back!), page.closes], [[1, 3, 2], -1, -0.5, false]);
  for (const to of [-7, -4, -3]) assert.ok(prism([-4, 0], [-2, 1], [-3, 2], to).closes);
});

test("two ships and two flats", () => {
  const S = [-1, 0, 1, 2];
  for (const x of [-2, 0, 3]) for (const y of [0, 2]) for (const v of S.flatMap((a) => S.map((b): Pt => [a, b]))) for (const w of S.flatMap((a) => S.map((b): Pt => [a, b]))) {
    const r = voyages([0, 0], v, [x, y], w);
    const at = (t: number) => Math.hypot(x + t * (w[0] - v[0]), y + t * (w[1] - v[1]));
    const met = span(-36, 36).filter((t) => at(t / 6) < 1e-9);
    assert.equal(met.length > 0, r.does === "together" || r.does === "meet");
    if (r.does === "meet") assert.ok(at(num(r.time)) < 1e-9);
    if (r.does === "skew" && r.tracks === "cross") {
      assert.deepEqual(r.at.map((c) => Math.round(num(c) * 1e6) + 0), [0, 1].map((i) => Math.round(num(r.first) * v[i] * 1e6) + 0));
      assert.deepEqual(r.at.map((c) => Math.round(num(c) * 1e6) + 0), [0, 1].map((i) => Math.round(([x, y][i] + num(r.second) * w[i]) * 1e6) + 0));
    }
  }
  // over the field with two elements every pair of flats in dimension 3, by lists
  const all = upTo(8);
  const subspaces = [...new Set(all.flatMap((a) => all.flatMap((b) => all.map((c) => [...new Set(all.map((m) => (m & 1 ? a : 0) ^ (m & 2 ? b : 0) ^ (m & 4 ? c : 0)))].sort().join()))))].map((s) => s.split(",").map(Number));
  assert.equal(subspaces.length, 16);
  const seen = new Set<string>();
  for (const U of subspaces) for (const W of subspaces) for (const p of all) {
    const [k, s] = [U.filter((x) => W.includes(x)), new Set(U.flatMap((x) => W.map((y) => x ^ y)))];
    const meet = s.has(p);
    const join = Math.log2(meet ? s.size : 2 * s.size);
    seen.add([Math.log2(U.length), Math.log2(W.length), Math.log2(k.length), meet, join].join());
  }
  const said = new Set(span(0, 3).flatMap((d) => span(0, 3).flatMap((e) => together(3, d, e).flatMap((r) => [[d, e, r.k, true, r.meet].join(), ...(r.miss === null ? [] : [[d, e, r.k, false, r.miss].join()])]))));
  assert.deepEqual([...seen].sort(), [...said].sort());
});

test("nine players: a shift keeps every evening, and the parallelograms agree with it", () => {
  for (const a of PLAYERS) for (const b of PLAYERS) if (a !== b) {
    const to = Object.fromEntries(PLAYERS.map((r) => [r, goes(a, b, r).to]));
    assert.equal(new Set(Object.values(to)).size, 9);
    assert.ok(PLAYERS.every((r) => to[r] !== r && to[to[to[r]]] === r && meets(r, to[r]) === meets(a, b)));
    for (const e of EVENINGS) for (const t of e.tables) assert.ok(e.tables.includes([...t].map((r) => to[r]).sort().join("")));
  }
  assert.equal(TABLES.length, 13);
  const people = [...new Set(TABLES.join(""))];
  for (const [x, y] of people.flatMap((x) => people.map((y) => [x, y]))) if (x !== y) assert.equal(TABLES.filter((t) => t.includes(x) && t.includes(y)).length, 1);
  for (const t of TABLES) for (const e of without(t)) assert.deepEqual([e.tables.map((s) => s.length), new Set(e.tables.join("")).size], [[3, 3, 3], 9]);
});

test("convex: hulls, weights, crossings, and the nearest difference", () => {
  const G = span(-2, 2).flatMap((x) => span(-2, 2).map((y): Pt => [x, y]));
  const sets: Pt[][] = [[[0, 0]], [[-1, 0], [1, 0]], [[-1, -1], [0, 0], [2, 2]], [[-2, 0], [1, -2], [2, 1], [0, 0], [1, 0]], [[-1, -1], [1, -1], [1, 1], [-1, 1], [0, -1]]];
  const inside = (s: Pt[], x: Pt) => s.some((a) => s.some((b) => s.some((c) => {
    const o = cross(a, b, c);
    if (!o) return [[a, b], [b, c], [a, c]].some(([u, v]) => !cross(u, v, x) && (x[0] - u[0]) * (x[0] - v[0]) <= 0 && (x[1] - u[1]) * (x[1] - v[1]) <= 0);
    return [cross(a, b, x), cross(b, c, x), cross(c, a, x)].every((v) => v * o >= 0);
  })));
  for (const s of sets) for (const x of G) {
    const r = inHull(s, x);
    assert.equal(!!r && "from" in r, inside(s, x));
    if (r && "from" in r) {
      assert.ok(r.weights.every((w) => w > 0) && r.weights.reduce((a, b) => a + b) === r.of && r.from.length <= 3);
      assert.deepEqual([0, 1].map((i) => r.weights.reduce((t, w, k) => t + w * r.from[k][i], 0)), x.map((v) => v * r.of + 0));
    }
    if (r && "edge" in r) assert.ok(s.every((p) => cross(...r.edge, p) >= 0) && cross(...r.edge, x) < 0);
    if (hull(s).length > 2) assert.equal(inPolygon(hull(s), x), inside(s, x));
    for (const o of sets) {
      const moved = o.map((p): Pt => [p[0] + x[0], p[1] + x[1]]);
      const n = nearest(hull(differences(s, moved)));
      const m = differences(s, moved);
      if (n.zero === "outside") assert.ok(m.every((d) => d[0] * n.p[0] + d[1] * n.p[1] >= n.p[0] ** 2 + n.p[1] ** 2 - 1e-9));
      else assert.ok(inside(hull(m), [0, 0]));
    }
  }
  for (const [a, b] of pairs(5) as Pt[]) for (const [c, d] of pairs(5) as Pt[]) {
    const r = runs([[a, b], [c, d], [1, 5], [b, c]], ([x, y]) => 2 * x + 2 * y - 7);
    assert.equal(r.crossed.filter(Boolean).length % 2, 0);
  }
  for (const p of G) {
    const T: Pt[] = [[0, 2], [-1, -1], [2, 0]];
    const { w, of } = weights(T, p);
    assert.ok(of > 0 && w[0] + w[1] + w[2] === of);
    assert.deepEqual([0, 1].map((i) => w.reduce((t, x, k) => t + x * T[k][i], 0)), p.map((v) => v * of + 0));
  }
});

test("two lines have one common point, on the ground or at infinity", () => {
  const S = span(-2, 2);
  for (const a of S) for (const b of S) for (const c of S) for (const two of [[1, 1, 1], [2, -1, 0], [0, 0, 1], [0, 0, 0]] as [number, number, number][]) {
    const r = common([a, b, c], two);
    if (r.kind === "no line") assert.ok([[a, b, c], two].some((l) => l.every((x) => !x)));
    else if (r.kind === "same") assert.ok([a * two[1] - b * two[0], a * two[2] - c * two[0], b * two[2] - c * two[1]].every((x) => !x));
    else {
      const [h, x, y] = r.at;
      assert.ok(a * x + b * y === c * h && two[0] * x + two[1] * y === two[2] * h && (h !== 0) === (r.kind === "ground"));
    }
  }
  assert.deepEqual(lowest([q(-1, 2), NONE, q(3, 4)]), [2, 0, -3]);
});

test("a photograph of a road: every post is where it is seen, and its number is the product of two ratios", () => {
  for (const [one, two] of [[10, 18], [15, 25], [12, 24], [10, 22]]) {
    const f = photos.photo(one, two);
    assert.deepEqual([0, 1, 2].map((s) => photos.seen(f, s)), [0, one, two]);
    const end = photos.horizon(f);
    assert.equal(end === null, two === 2 * one);
    for (let x = 1; x < 60; x++) {
      const s = photos.post(f, x);
      if (s === "end") assert.equal(num(end!), x);
      if (s === null || s === "end") continue;
      assert.ok(Math.abs(photos.seen(f, num(s))! - x) < 1e-9);
      if (x === one) continue;
      // A the end of the road, B the post 0, C the post 1, D the car
      const [k, l] = photos.factors(end, q(0), q(one), q(x));
      assert.ok(zero(sub(mul(k, l), s)));
    }
  }
});

test("a painting in a photograph: there and back, on halves too, and the point beside the sheet", () => {
  const four: photos.Four = [[0, 0], [12, 2], [10, 9], [1, 7]];
  const f = photos.factorsOf(four)!;
  assert.ok(photos.whole(f.exact));
  [[0, 0], [1, 0], [1, 1], [0, 1]].forEach(([u, v], i) => {
    const p = photos.forth(four, f.exact, u, v)!;
    assert.ok(plane.near(p, four[i]));
    assert.deepEqual(photos.back(four, f.exact, four[i])!.map(num), [u, v]);
  });
  for (const p of [[4.5, 3], [6, 5.5], [2.5, 2.5]] as Pt[]) {
    const [u, v] = photos.back(four, f.exact, p)!.map(num);
    assert.ok(plane.near(photos.forth(four, f.exact, u, v)!, p));
  }
  assert.equal(photos.factorsOf([[0, 0], [1, 1], [2, 2], [0, 3]]), null);
  const [l, m] = [(x: number): Pt => [x, 1 + x / 4], (x: number): Pt => [x, 9 - x / 4]];
  for (const [b, c, b2, c2, o] of [[1, 10, 5, 7, 0.3], [2, 9, 8, 3, 0.5], [10, 3, 1, 8, 0.7]]) {
    const X: Pt = [5, 7];
    const O: Pt = [X[0] + o * (l(b)[0] - X[0]), X[1] + o * (l(b)[1] - X[1])];
    const r = photos.beyond([l(0), l(1)], [m(0), m(1)], X, l(b), m(c), l(b2), m(c2), O)!;
    assert.ok(plane.near(r.goal!, [16, 5]) && photos.off(photos.join(X, r.Y!), r.goal!) < 1e-9);
  }
});

test("motions: their kinds, two turns taken back, mirrors for the trees, and squared paper", () => {
  for (const turn of [0, 30, 90, 180, 255])
    for (const over of [false, true])
      for (const by of [[0, 0], [3, 1], [-2, 5]] as Pt[]) {
        const f = { turn, over, by };
        const k = plane.kindOf(f);
        if (k.kind === "turn") assert.ok(plane.near(plane.act(f, k.centre), k.centre));
        if (k.kind === "reflection" || k.kind === "glide") {
          assert.ok(over && plane.near(plane.act(f, k.at), [k.at[0] + k.along[0], k.at[1] + k.along[1]]));
          assert.equal(k.kind === "reflection", Math.hypot(...k.along) < 1e-7);
        }
      }
  const [P, R] = [[1, 2], [4, 6]] as Pt[];
  for (const [a, b] of [[90, 90], [60, 90], [40, 130]]) {
    const last = plane.kindOf(plane.rounds(P, a, R, b)[4]);
    assert.ok(last.kind === "shift" && Math.abs(Math.hypot(...last.by) - 4 * plane.sin(a / 2) * plane.sin(b / 2) * 5) < 1e-9);
  }
  const trees: Pt[] = [[0, 0], [3, 1], [1, 3], [4, 4], [-1, 2]];
  for (const over of [false, true])
    for (const turn of [0, 45, 110]) {
      const goal = trees.map((p) => plane.act({ turn, over, by: [2, -3] }, p));
      const steps = plane.mirrors(trees, goal);
      const used = steps.filter((s) => s.mirror).length;
      assert.ok(used <= 3 && used % 2 === (over ? 1 : 0) && steps.slice(3).every((s) => !s.mirror));
      assert.ok(trees.every((p, i) => plane.near(plane.act(steps.at(-1)!.after, p), goal[i])));
    }
  for (let a = -4; a <= 4; a++)
    for (let b = -4; b <= 4; b++) {
      const { far, box, one } = plane.halfway([a, b]);
      const king = (x: number, y: number) => Math.max(Math.abs(x), Math.abs(y));
      assert.equal(one, box[0][0] === box[1][0] && box[0][1] === box[1][1]);
      for (const x of [box[0][0], box[1][0]]) for (const y of [box[0][1], box[1][1]]) assert.ok(king(x, y) === far / 2 && king(a - x, b - y) === far / 2);
      for (let c = -4; c <= 4; c++)
        for (let d = -4; d <= 4; d++) {
          const t = plane.triangle([a, b], [c, d]);
          assert.equal(Number.isInteger(t.area), true);
          if (a || b) assert.ok(new Set(t.squares).size > 1);
          const k = plane.corner([a, b], [-5, 0], [5, 0]);
          assert.equal(k.inner, a * a + b * b - 25);
        }
    }
});

test("a brooch has the turns and mirrors that were ordered, unless its arrow lies on a mirror", () => {
  const free: plane.Arrow = [[1, 0.5], [2.5, 0]];
  for (let m = 1; m <= 8; m++) {
    assert.deepEqual([plane.brooch(free, m, false).length, plane.symmetries(plane.brooch(free, m, false)).turns, plane.symmetries(plane.brooch(free, m, false)).mirrors.length], [m, m, m === 1 ? 1 : 0]); // a single arrow has the mirror along itself
    const both = plane.symmetries(plane.brooch(free, m, true));
    assert.deepEqual([both.turns, both.mirrors.length], [m, m]);
    // an arrow that points away from the middle brings mirrors with it
    assert.equal(plane.symmetries(plane.brooch([[0, 1], [0, 2]], m, false)).mirrors.length, m);
  }
});

test("five solids: their numbers, what sits inside, and all their turns", () => {
  const turns = [12, 24, 24, 60, 60];
  SOLIDS.forEach(({ p, q: k, solid }, i) => {
    const r = room(p, k);
    assert.deepEqual([solid.corners.length, solid.edges.length, solid.faces.length], [r.corners, r.edges, r.faces]);
    assert.equal(r.corners - r.edges + r.faces, 2);
    assert.ok(Math.abs(r.gap * r.corners - 720) < 1e-9 && solid.faces.every((f) => f.length === p));
    assert.equal(middles(solid).length, r.faces);
    let count = 1;
    for (const over of ["corner", "edge", "face"] as const) {
      const e = poles(i, over);
      assert.equal(e.many * e.order, turns[i]);
      count += (e.many * (e.order - 1)) / 2;
      for (let d = 6; d < 360; d += 6) assert.equal(keeps(solid, e.axis, d), d % (360 / e.order) === 0);
    }
    assert.equal(count, turns[i]);
  });
  assert.deepEqual([room(6, 3).kind, room(7, 3).kind, room(3, 6).kind, room(4, 4).kind], ["floor", "too much", "floor", "floor"]);
});

test("half of glass: one line through two points, one common point, and a figure that need not close", () => {
  const dots: glass.Point[] = [[-3, 1], [-1, -2], [0, 2], [2, 1], [3, -3], [2, 4]].map(([x, y]) => [q(x), q(y)]);
  for (const p of dots)
    for (const r of dots) {
      if (p === r) continue;
      const l = glass.line(p, r);
      assert.ok(glass.on(l, p) && glass.on(l, r));
      for (const s of dots) {
        if (glass.on(l, s)) continue;
        const x = glass.meet(l, glass.line(p, s))!;
        assert.ok(zero(sub(x[0], p[0])) && zero(sub(x[1], p[1])));
      }
    }
  assert.equal(glass.desargues(40).closes, true);
  assert.equal(glass.desargues(-40).closes, true);
  assert.ok(upTo(15).map((i) => glass.desargues(i)).some((d) => d.closes === false));
  const [i, j, k]: glass.H[] = [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
  assert.ok(glass.equal(glass.times(i, j), k) && glass.equal(glass.times(j, i), [0, 0, 0, -1]));
  assert.equal(glass.spell([1, -1, 0, 2]), "1 − i + 2k");
});

test("two tables on each other, the sums of squares, and which decks are excluded", () => {
  for (let n = 2; n <= 12; n++)
    for (let m = 0; m < n; m++)
      for (let k = 0; k < n; k++) {
        const o = overlay(n, m, k);
        assert.equal(o.all, gcd(m - k, n) === 1);
        assert.equal(o.pairs, (n * n) / gcd(m - k, n));
        assert.deepEqual(o.latin, [o.a, o.b].map((t) => t.every((r, x) => new Set(r).size === n && new Set(t.map((s) => s[x])).size === n)));
      }
  for (const x of [[1, 2, 3, 4, 5, 6, 7], [0, -3, 2, 9, 0, 1, -8]]) assert.equal(sums(x).left, sums(x).right);
  for (let a = 0; a < 7; a++) for (let b = 0; b < a; b++) assert.equal(CARDS.filter((c) => c.includes(a) && c.includes(b)).length, 1);
  assert.deepEqual([6, 14, 21, 22].map((n) => order(n).verdict), Array(4).fill("excluded"));
  assert.deepEqual([7, 8, 9, 10, 12].map((n) => order(n).verdict), ["field", "field", "field", "computer", "open"]);
});
