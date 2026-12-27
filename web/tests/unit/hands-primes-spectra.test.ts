import assert from "node:assert/strict";
import test from "node:test";
import { basis, quotient, rest } from "../../components/study/hands/ring-gauss/classes.ts";
import { island, isStone, shore } from "../../components/study/hands/ring-gauss/stones.ts";
import { GAUSS, divide, euclid, mirror, nearest, norm, primesTo, rootFor, say, times, withNorm, type Num } from "../../components/study/hands/ring-quadratic/ring.ts";
import { answer, failing, index, inI, wins } from "../../components/study/hands/ring-near/game.ts";
import { PRIMES, coefficients, matrix, mul, rankAt } from "../../components/study/hands/ring-near/ranks.ts";
import { at, atModulo, factors, over, roots } from "../../components/study/hands/ring-spec/numbers.ts";

const box = (r: number) => Array.from({ length: (2 * r + 1) ** 2 }, (_, i): Num => [(i % (2 * r + 1)) - r, Math.floor(i / (2 * r + 1)) - r]);
const FIVE = [GAUSS, { t: 0, k: 2, sign: "√−2" }, { t: 1, k: 1, sign: "θ" }, { t: 1, k: 2, sign: "θ" }, { t: 1, k: 3, sign: "θ" }];

test("numbers x + yθ: the norm is z times its mirror image, and the nearest number is the nearest of all", () => {
  for (const r of [...FIVE, { t: 0, k: 5, sign: "√−5" }, { t: 1, k: 5, sign: "θ" }]) {
    for (const z of box(3)) {
      assert.deepEqual(times(r, z, mirror(r, z)).map((v) => v + 0), [norm(r, z), 0]);
      const point: Num = [z[0] / 7, z[1] / 7];
      const least = Math.min(...box(3).map((q) => norm(r, [point[0] - q[0], point[1] - q[1]])));
      assert.ok(Math.abs(nearest(r, point).d2 - least) < 1e-9);
      for (const b of box(2)) {
        if (!norm(r, b)) continue;
        const { q, rest: left } = divide(r, z, b);
        const [x, y] = times(r, q, b);
        assert.deepEqual([x + left[0], y + left[1]], z);
      }
    }
  }
  assert.equal(say(GAUSS, [-28, 15]), "−28 + 15i");
  assert.equal(say(GAUSS, [0, -1]), "−i");
});

test("a root modulo p gives a number of norm p in the five rings, and not always for √−5", () => {
  for (const r of FIVE)
    for (const p of primesTo(113)) {
      const a = rootFor(r, p);
      assert.equal(a !== null, withNorm(r, p).length > 0);
      if (a !== null) assert.equal(norm(r, euclid(r, [p, 0], [a, 1]).last!), p);
    }
  const r = { t: 0, k: 5, sign: "√−5" };
  for (const p of primesTo(113)) {
    if (rootFor(r, p) === null) assert.equal(withNorm(r, p).length, 0);
    else assert.equal(withNorm(r, p).length > 0, withNorm(r, 2 * p).length === 0);
  }
  assert.deepEqual(euclid(FIVE[1], [1009, 0], [55, 1]).last, [19, -18]);
});

test("classes modulo a Gaussian integer: two numbers have the same rest exactly if z divides the difference", () => {
  for (const z of box(3)) {
    const { N } = basis(z);
    const all = box(4);
    for (const v of all) for (const w of box(2)) {
      const d: Num = [v[0] - w[0], v[1] - w[1]];
      assert.equal(rest(z, v).join() === rest(z, w).join(), N ? quotient(z, d) !== null : !d[0] && !d[1]);
    }
    if (N) assert.equal(new Set(box(N).map((v) => rest(z, v).join())).size, N);
  }
});

test("stones: exactly the Gaussian integers that cannot be split, and the islands of the text", () => {
  const small = box(7).filter((z) => norm(GAUSS, z) > 1);
  for (const z of box(6)) {
    const n = norm(GAUSS, z);
    const split = small.some((a) => norm(GAUSS, a) < n && quotient(a, z) !== null);
    assert.equal(!!isStone(...z), n > 1 && !split);
  }
  assert.deepEqual([2, 4, 8].map((s) => island([1, 1], s).length), [100, 720, 2996]);
  assert.equal(shore([20, 5]).d2 > 1, true);
});

test("polynomials modulo p, exponents, and the points over p of a square root of d", () => {
  for (const n of [1, -12, 50, 97, 370500]) assert.equal(factors(n).reduce((m, [p, e]) => m * p ** e, 1), Math.abs(n));
  for (let x = -9; x < 9; x++) assert.equal(atModulo([-6, 0, 1], x, 7), (((at([-6, 0, 1], x) % 7) + 7) % 7));
  assert.deepEqual(roots([1, 0, 1], 5), [2, 3]);
  for (let d = -12; d <= 12; d++)
    for (const p of primesTo(23)) assert.equal(over(d, p) === "double", p === 2 || d % p === 0);
});

test("the game: an answer to every number but 0, and the points at which a pair fails", () => {
  const mine = box(9).filter((z) => inI(z) && norm({ t: 0, k: 5, sign: "" }, z));
  for (const a of mine) assert.ok(wins(a, answer(a)));
  for (const a of mine.filter((z) => Math.abs(z[0]) < 7 && Math.abs(z[1]) < 4))
    for (const b of mine.filter((z) => Math.abs(z[0]) < 7 && Math.abs(z[1]) < 4)) {
      assert.equal(index([a, b]) % 2, 0);
      assert.equal(failing(a, b).length === 0, wins(a, b), `${a} and ${b}`);
    }
  // The text: with 10 exactly those with x and y odd and x not divisible by 5.
  for (const [x, y] of box(9)) assert.equal(wins([10, 0], [x, y]), x % 2 !== 0 && y % 2 !== 0 && x % 5 !== 0);
});

test("a matrix with the ranks that were asked for", () => {
  for (let i = 0; i < 27; i++) {
    const ranks = [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)];
    const e = matrix(ranks);
    assert.deepEqual(mul(e, e), e);
    PRIMES.forEach((p, j) => {
      assert.equal(rankAt(e, p), ranks[j]);
      coefficients(e).forEach((c, r) => assert.equal(c % p, r === ranks[j] ? 1 : 0));
    });
  }
});
