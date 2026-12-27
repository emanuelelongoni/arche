import assert from "node:assert/strict";
import test from "node:test";
import { books, euclid, gcd, mod, pay, solutions, solve, splittings, squares, upTo, whole } from "../../components/study/hands/nt-division/whole.ts";
import { divide, period, roots, second, square, start, table } from "../../components/study/hands/nt-digits/digits.ts";
import { NUMBERS, ONE, between, convergents, digits, near, sqrt } from "../../components/study/hands/nt-approx/number.ts";
import { exponents, lever, times } from "../../components/study/hands/nt-places/sizes.ts";
import { clear, cube, cubic, isWhole, missing, moves, num, powers, thirdWhole } from "../../components/study/hands/nt-whole/field.ts";
import { choose, factor, ideal, isPrime, modulo, primes, size, smallPair, times as product, values, ways, type Z } from "../../components/study/hands/nt-whole/prime.ts";
import { classes, climb, descend, fails, four, halfFails, isSquareMod, quartic, reach, reason, represent, squareAt, symbol } from "../../components/study/hands/nt-quadratic/symbol.ts";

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
    const [c, d, x] = [convergents(v, 11), digits(v, 11), Number(v) / Number(ONE)];
    c.slice(0, 9).forEach(({ p, q }, k) => {
      const error = Number(BigInt(q) * v - BigInt(p) * ONE) / Number(ONE) / q;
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
