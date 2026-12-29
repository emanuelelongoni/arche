import assert from "node:assert/strict";
import test from "node:test";
import { coin, coins, fact, rest, whole } from "../../components/study/hands/ana-series/bank.ts";
import { block, ends, tips } from "../../components/study/hands/ana-series/books.ts";
import { faded, fate, partial, plain, point, seen, share } from "../../components/study/hands/ana-series/border.ts";
import { GAMMA, PIECES, between, blocks, estimate, over, quotient } from "../../components/study/hands/ana-series/factorials.ts";
import { PAIRS, shapes, start, steer } from "../../components/study/hands/ana-series/orders.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
const sum = (list: number[]) => list.reduce((a, b) => a + b, 0);

test("no pile of four books that stands reaches farther than 25/24", () => {
  assert.deepEqual(ends([12, 6, 4, 3]), [25, 13, 7, 3]);
  let best: number[][] = [];
  let far = 0;
  for (let a = 0; a <= 13; a++)
    for (let b = 0; b <= 13; b++)
      for (let c = 0; c <= 13; c++)
        for (let d = 0; d <= 13; d++) {
          const pile = [a, b, c, d];
          const holds = [0, 1, 2, 3].every((k) => sum(pile.slice(0, k + 1).map((v, i) => (i + 1) * v)) <= 12 * (k + 1));
          assert.equal(tips(pile) === 0, holds);
          if (!holds) continue;
          const reach = ends(pile)[0];
          if (reach > far) [far, best] = [reach, []];
          if (reach === far) best.push(pile);
        }
  assert.equal(far, 25);
  assert.deepEqual(best, [[12, 6, 4, 3]]);
  for (let i = 0; i < 4; i++) assert.ok(tips([12, 6, 4, 3].map((v, j) => v + (i === j ? 1e-6 : 0))) > 0);
});

test("blocks lie between their bounds", () => {
  for (const s of [0.5, 1, 1.2, 2])
    for (let k = 0; k < 10; k++) {
      const top = 2 ** ((1 - s) * k);
      assert.ok(block(s, k) <= top + 1e-12 && block(s, k) >= top * 2 ** -s - 1e-12);
    }
});

test("equal dates are the best, and no fraction is e", () => {
  near(coin([0.25, 0.5, 0.75]), 1.25 ** 4);
  for (let a = 1; a < 98; a += 3) for (let b = a + 1; b < 99; b += 2) for (let c = b + 1; c < 100; c += 2) assert.ok(coin([a / 100, b / 100, c / 100]) <= 1.25 ** 4 + 1e-12);
  assert.deepEqual(coins([6, 24, 25, 45]), coins([6, 25, 24, 45]));
  assert.deepEqual(coins([25, 25, 25, 25]), { v: 2.4414, exact: false });
  assert.deepEqual(coins([50, 50, 0, 0]), { v: 2.25, exact: true });
  assert.equal(whole(7), 13700);
  for (let q = 1; q <= 9; q++) {
    assert.ok(Number.isInteger(whole(q)));
    near(whole(q) + rest(q), fact(q) * Math.E, 1e-8);
    assert.ok(rest(q) > 0 && rest(q) < 1 / q);
  }
});

test("a head start of more than a quarter, and one that melts away", () => {
  for (let n = 1; n <= 100; n++) {
    assert.ok(sum(start(n, 1)) > 0.25 && sum(start(n, 1)) < 0.5);
    assert.ok(sum(start(n, 2)) < 1 / (4 * n));
  }
});

test("steering comes to every goal, and takes each payment once", () => {
  for (let t = -10; t <= 30; t++) {
    const { terms, sums } = steer(t / 10, 5000);
    near(sums[5000], t / 10, 0.02);
    assert.equal(new Set(terms).size, 5000);
    const odd = terms.filter((v) => v > 0);
    assert.deepEqual(odd, odd.map((_, i) => 2 * i + 1));
  }
});

test("the square settles down, the triangle does not always", () => {
  near(shapes(PAIRS[0], 40).triangle, 4, 1e-6);
  const mixed = shapes(PAIRS[1], 400);
  near(mixed.square, mixed.triangle, 0.05);
  const [a, b] = [shapes(PAIRS[2], 200), shapes(PAIRS[2], 201)];
  near(a.square, b.square, 0.1);
  assert.ok(Math.abs(a.triangle - b.triangle) >= 1);
});

test("on the border: what the partial sums do", () => {
  const far = (r: number, a: number, p: number) => Math.hypot(...partial(point(r, a), p, 4000)[4000].map((v, i) => v - partial(point(r, a), p, 3000)[3000][i]) as [number, number]);
  assert.equal(fate(100, 60, 1), "signs");
  assert.ok(far(100, 60, 1) < 1e-3);
  assert.equal(fate(100, 0, 1), "away");
  assert.ok(far(100, 0, 1) > 0.25);
  assert.equal(fate(100, 0, 2), "all");
  assert.equal(fate(100, 90, 0), "round");
  near(Math.hypot(...partial(point(100, 90), 0, 400)[400]), 0, 1e-9);
  assert.equal(fate(95, 0, 0), "all");
  assert.equal(fate(105, 180, 2), "none");
});

test("both averages of a rhythm go to its share", () => {
  for (const on of [[true, false, false, true, false], [true, false], [true, true, true, false, false, false, true]]) {
    near(faded(on, 0.99999), share(on), 1e-3);
    near(plain(on, 70000), share(on), 1e-3);
    const direct = sum(Array.from({ length: 4000 }, (_, k) => (on[k % on.length] ? 0.1 * 0.9 ** k : 0)));
    near(faded(on, 0.9), direct);
  }
});

test("where to divide one piece, and the number C", () => {
  near(blocks(PIECES[0].f, 0.5), PIECES[0].area);
  near(blocks(PIECES[1].f, 1 / 3), PIECES[1].area);
  near(blocks(PIECES[2].f, 2 / 3), PIECES[2].area);
  const C = Math.sqrt(2 * Math.PI);
  near(quotient(1), Math.E);
  for (const n of [1, 2, 5, 34, 1000]) assert.ok(between(n)[0] < C && C < between(n)[1]);
});

test("corrections help until there are too many", () => {
  near(over(1), 1 / 12);
  near(over(3), 1 / 252);
  // Each number from the sum of all 1/k^2j.
  for (let j = 2; j <= 15; j++) {
    const zeta = sum(Array.from({ length: 400 }, (_, k) => (400 - k) ** (-2 * j)));
    const size = Array.from({ length: 2 * j }, (_, i) => (i + 1) / (2 * Math.PI)).reduce((a, b) => a * b, 2 * zeta) / (2 * j);
    near((over(j) * (j % 2 ? 1 : -1)) / size, 1, 1e-6);
  }
  for (const n of [1, 2, 3, 4]) {
    const off = Array.from({ length: 16 }, (_, m) => Math.abs(estimate(n, m) - GAMMA));
    assert.equal(off.indexOf(Math.min(...off)), 3 * n);
  }
});

test("on the border: only what is on the way is drawn", () => {
  // A step far outside of the picture is not drawn, although cut coordinates would lead it through the middle.
  assert.equal(seen([[3787, 1643], [-1506, -3650]], 0, 460), "");
  assert.equal(seen([[10, 10], [20, 30], [20, 600], [30, 600], [30, 40]], 0, 460), "M10.0 10.0L20.0 30.0L20.0 460.0M30.0 460.0L30.0 40.0");
  assert.equal(seen([[-100, 230], [560, 230]], 0, 460), "M0.0 230.0L460.0 230.0");
});
