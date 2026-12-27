import assert from "node:assert/strict";
import test from "node:test";
import { books, euclid, gcd, mod, pay, solutions, solve, splittings, squares, upTo, whole } from "../../components/study/hands/nt-division/whole.ts";
import { divide, period, roots, second, square, start, table } from "../../components/study/hands/nt-digits/digits.ts";
import { NUMBERS, ONE, between, convergents, digits, near, sqrt } from "../../components/study/hands/nt-approx/number.ts";
import { exponents, lever, times } from "../../components/study/hands/nt-places/sizes.ts";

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
