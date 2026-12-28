import assert from "node:assert/strict";
import test from "node:test";
import { above, area, around, crossings, distance, highest, least, line, LINES, back, moved, mul, inverse, polar, power, product, regions, ROUND, said, size, sub, turns, type Point } from "../../components/study/hands/ana-complex/loops.ts";
import { block, cut, hits, measures, ways } from "../../components/study/hands/ana-fourier/more.ts";
import { caught, fejer, highest as largest, meanSquare, saw, sawSum, sawTop, share, shares, sum, value } from "../../components/study/hands/ana-fourier/waves.ts";
import { after, error, wound } from "../../components/study/hands/ana-transform/bells.ts";

const near = (x: number, y: number, e = 1e-6) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);
let seed = 7;
const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const midpoints = (f: (x: number) => number, a: number, b: number, n = 24000) => Array.from({ length: n }, (_, i) => f(a + ((i + 0.5) * (b - a)) / n)).reduce((s, v) => s + v, 0) * ((b - a) / n);

test("shares of a drawn function: the formula agrees with the integral, with and without a jump", () => {
  for (let t = 0; t < 4; t++) {
    const h = Array.from({ length: 13 }, () => Math.round(random() * 20 - 10) / 10);
    if (t % 2) h[12] = h[0];
    for (const n of [0, 1, 2, 5, 12]) {
      const [a, b] = share(h, n);
      near(a, midpoints((x) => value(h, x) * Math.cos(2 * Math.PI * n * x), 0, 1), 1e-5);
      near(b, midpoints((x) => -value(h, x) * Math.sin(2 * Math.PI * n * x), 0, 1), 1e-5);
    }
    near(meanSquare(h), midpoints((x) => value(h, x) ** 2, 0, 1), 1e-5);
    // The best sum, and the price of another number in front of the newest waves.
    const c = shares(h, 3);
    const left = (part: number) => midpoints((x) => (value(h, x) - sum(c, x, (n) => (n === 3 ? part : 1))) ** 2, 0, 1);
    near(left(1), meanSquare(h) - caught(c), 1e-5);
    near(left(1.4) - left(1), 0.16 * 2 * size(c[3]) ** 2, 1e-5);
    // The averages stay between the lowest and the highest value.
    const d = shares(h, 9);
    for (let i = 0; i < 200; i++) {
      const v = sum(d, i / 200, fejer(9));
      assert.ok(v <= Math.max(...h) + 1e-9 && v >= Math.min(...h) - 1e-9);
    }
    near(sum(d, 0.3, fejer(9)), Array.from({ length: 9 }, (_, k) => sum(d.slice(0, k + 1), 0.3)).reduce((s, v) => s + v, 0) / 9);
    // n times the share tends to the jump over 2π; without a jump n² times the share repeats itself.
    near(500 * size(share(h, 500)), Math.abs(h[0] - h[12]) / (2 * Math.PI), 0.02);
    if (t % 2) near(25 * size(share(h, 5)), 289 * size(share(h, 17)));
  }
});

test("the saw: its highest places", () => {
  for (const [N, top] of [[5, 0.504], [10, 0.543], [50, 0.58]]) near(sawTop(N)[1], top, 6e-4);
  near(sawTop(87, true)[1], 0.45360533, 1e-7);
  near(sawTop(91, true)[1], 0.45450907, 1e-7);
  for (const N of [1, 2, 7, 40]) {
    const all = Array.from({ length: 5000 }, (_, i) => i / 10000);
    near(sawTop(N)[1], Math.max(...all.map((x) => sawSum(N, x))), 1e-3);
    near(sawTop(N, true)[1], Math.max(...all.map((x) => sawSum(N, x, true))), 1e-3);
    assert.ok(sawTop(N, true)[1] < 0.5);
    for (const x of all) assert.ok(sawSum(N, x) <= sawTop(N)[1] + 1e-12 && sawSum(N, x, true) <= sawTop(N, true)[1] + 1e-9);
  }
  near(sawSum(4000, 0.2), saw(0.2), 1e-3);
});

test("closed ways: turns, crossings, areas and the numbers of the regions", () => {
  for (let t = 0; t < 300; t++) {
    const w = Array.from({ length: 6 }, (): Point => [Math.round(random() * 14 - 7) / 2, Math.round(random() * 10 - 5) / 2]);
    const a: Point = [Math.round(random() * 40 - 20) / 10, Math.round(random() * 40 - 20) / 10];
    const n = turns(w, a);
    if (n === null) {
      assert.ok(distance(w, a) < 1e-9);
      continue;
    }
    for (const ray of [0.137, 45.137, 200.137]) assert.equal(crossings(w, a, ray).reduce((s, c) => s + c.sign, 0), n);
    if (t < 20) {
      let [conj, winding] = [0, 0];
      for (let i = 0; i < 6; i++) {
        const [p, d] = [w[i], sub(w[(i + 1) % 6], w[i])];
        const at = (s: number): Point => [p[0] + s * d[0], p[1] + s * d[1]];
        conj += midpoints((s) => mul([at(s)[0], -at(s)[1]], d)[1], 0, 1, 2000);
        if (distance(w, a) > 0.2) winding += midpoints((s) => mul(d, inverse(sub(at(s), a)))[1], 0, 1, 4000);
      }
      near(conj, 2 * area(w), 1e-6);
      if (distance(w, a) > 0.2) near(winding, 2 * Math.PI * n, 1e-3);
      for (const r of regions(w)) assert.equal(r.n, turns(w, r.at));
    }
  }
});

test("zeros: the turns of the values, the moved zeros, and the least value at the edge", () => {
  const zeros: Point[] = [[0.7, 0.6], [-0.9, 0.3], [0.2, -0.9], [1.9, 0.9]];
  for (const c of [[0, 0], [0.9, -0.7], [2, 1.5], [-3, 0]] as Point[]) {
    const after = moved(zeros, c);
    for (const z of after) near(size(product(zeros, z, c)), 0, 1e-8);
    for (const R of [0.5, 1.4, 2.6]) {
      const way = Array.from({ length: 2000 }, (_, i) => product(zeros, polar(R, i / 2000), c));
      assert.equal(turns(way, [0, 0]), after.filter((z) => size(z) < R).length);
      near(least(zeros, R, c), Math.min(...way.map(size)), 1e-2);
    }
  }
  assert.equal(moved([[1, 1], [1, 1]], [0, 0]).length, 2);
});

test("pins, corners and the way back", () => {
  for (let n = 1; n <= 6; n++) {
    near(highest(Array.from({ length: n }, (_, i) => 0.13 + i / n))[1], 2);
    assert.ok(highest(Array.from({ length: n }, random))[1] >= 2 - 1e-9);
    for (let k = 0; k <= 12; k++) near(size(sub(said(n, k, [0.6, 0.5]), power([0.6, 0.5], k % n))), 0);
  }
  for (let i = 0; i < 3; i++) for (const R of [0.5, 0.75, 1.25, 2, 6]) near(line(LINES[i], R) + back(LINES[i], R), R > 1 ? ROUND[i] : 0, 1e-5);
});

test("curves, blocks, weights and running intervals", () => {
  near(measures([[1, 1]]).L, 2 * Math.PI);
  near(measures([[2, 0.7]]).A, 2 * Math.PI * 0.49);
  for (let t = 0; t < 60; t++) {
    const { L, A } = measures([1, 2, 3, -1, -2].map((n): [number, number] => [n, Math.round(random() * 10) / 10]));
    assert.ok(4 * Math.PI * A <= L * L + 1e-6);
  }
  near(cut(10, 20, 0), Array.from({ length: 10 }, (_, k) => 1 / (k + 1)).reduce((s, v) => s + v, 0));
  near(cut(10, 30, 0), 0);
  assert.deepEqual([block(3, 5), block(3, 6), block(3, 7), block(3, 9), block(3, 10)], [1, 0, -1, -1 / 3, 0]);
  for (let m = -41; m <= 41; m++) assert.equal(ways([1, 3, 9, 27], m).length, Math.abs(m) <= 40 ? 1 : 0);
  assert.deepEqual(ways([1, 3, 9], 5), [[-1, -1, 1]]);
  assert.equal(ways([1, 2, 4, 8], 1).length, 4);
  for (let x = 0; x < 100; x++) {
    assert.equal(hits((k) => 2 ** -k, x / 100, 600, true).found.length, 1);
    assert.ok(hits((k) => 1 / k ** 2, x / 100, 600).found.length <= 2);
    assert.ok(hits((k) => 1 / k, x / 100, 600).found.length >= 6);
  }
});

test("the drawing of the best sum has room for every function", () => {
  for (const N of [0, 1, 3, 8]) for (const t of [0.3, 1, 2]) {
    const top = largest(N, t);
    for (let i = 0; i < 40; i++) {
      const h = Array.from({ length: 12 }, () => (i % 2 ? Math.sign(random() - 0.5) : 2 * random() - 1));
      const c = shares([...h, h[0]], N);
      for (let k = 0; k < 60; k++) assert.ok(Math.abs(sum(c, k / 60, (n) => (n === N ? t : 1))) <= top + 1e-9);
    }
  }
  near(largest(0, 2), 2);
});

test("bells: each transform is the integral of the one before, and the sums at the whole numbers", () => {
  const b = { a: 0.6, w: 0.8 };
  for (let k = 0; k < 4; k++)
    for (const x of [-0.7, 0, 0.4, 1.3]) {
      const turn = (y: number): Point => polar(1, -x * y);
      near(midpoints((y) => mul(after(k, b, y), turn(y))[0], -9, 9, 6000), after(k + 1, b, x)[0]);
      near(midpoints((y) => mul(after(k, b, y), turn(y))[1], -9, 9, 6000), after(k + 1, b, x)[1]);
    }
  for (const w of [0.3, 0.6, 1, 2]) for (const x of [0, 0.25, 0.5, 1]) near(wound(w, x) - w, error(w, x), 1e-9);
  // At the quarters every odd wave is exactly 0, and what is left is far below the rounding of the others.
  for (const x of [0.25, 0.75]) near(error(3, x) / (-6 * Math.exp(-36 * Math.PI)), 1, 1e-9);
});

test("zeros on the border: the leash that just reaches, and moved zeros too near the edge", () => {
  // f = z - (1.5 + 2i) and |c| = 1/2: the zero of f + c lies on the circle with the radius 3.
  const [a, c]: Point[] = [[1.5, 2], [-0.3, -0.4]];
  assert.notEqual(above([a], 3, size(c)), true);
  assert.ok(Math.abs(size(moved([a], c)[0]) - 3) < 5e-3);
  // Both zeros of z² + 0.2 + 0.3i lie just outside the radius 0.6.
  for (const z of moved([[0, 0], [0, 0]], [0.2, 0.3])) assert.ok(size(z) > 0.6 && size(z) - 0.6 < 5e-3);
});

test("the leash: safe only if every arc is, and narrow troughs are found", () => {
  const four: Point[] = [[-3, 0.1], [2, 2.2], [3.1, 1.3], [3, -1.5]];
  near(least(four, 3), 0.34855, 1e-4);
  assert.equal(above(four, 3, 0.7), false);
  assert.equal(above(four, 3, 0.3), true);
  // Three zeros a hair beside the edge: the least value is positive, but too small to tell from 0.
  assert.notEqual(above([[3, 0.1], [3, 0.1], [3, 0.1]], 3, 0), false);
  let undecided = 0;
  const at = (n: number) => ((n * 7919) % 61) / 10 - 3;
  for (let i = 0; i < 300; i++) {
    const zeros = Array.from({ length: 1 + (i % 4) }, (_, j): Point => [at(8 * i + j), at(8 * i + j + 31) * 0.9]);
    const [R, c] = [0.2 + (i % 29) / 10, [at(5 * i + 3) / 2, at(5 * i + 11) / 2] as Point];
    const safe = above(zeros, R, size(c));
    if (safe === null) undecided++;
    const inside = (l: Point[]) => l.filter((a) => size(a) < R).length;
    if (safe) assert.equal(inside(moved(zeros, c)), inside(zeros));
    if (zeros.every((a) => Math.abs(size(a) - R) > 0.02)) assert.equal(turns(around(zeros, R), [0, 0]), inside(zeros));
  }
  assert.ok(undecided < 5, `${undecided}`);
  // Safe, but by less than a millionth: undecided, and never said to be too long.
  assert.equal(above([[0, 0], [0, 0], [0, 0], [0.1, 2.1]], 1.1, size([0.3, 1.3])), null);
});

test("the drawn way of the values misses no zero at the edge, and no turn beside it", () => {
  const low = (w: Point[]) => Math.min(...w.map(size));
  // Two double zeros on the edge, and a double zero that appears there only with the constant.
  assert.ok(low(around([[1.2, 0.5], [1.2, 0.5], [-1, -0.4], [-1, -0.4]], 1.3)) < 1e-9);
  assert.ok(low(around([[1.7, 0.5], [0.7, 0.5], [3.2, 0.5], [-0.8, 0.5]], 1.3, [-1, 0])) < 1e-9);
  // Four zeros that fall together on the edge.
  assert.ok(low(around([[2, 0], [0, 0], [1, 1], [1, -1]], 1, [1, 0])) < 1e-9);
  for (const e of [1e-2, 1e-3, 1e-5]) for (const n of [1, 2, 3, 4]) for (const t of [0.1234, 0.5, 0.7777]) for (const s of [1, -1]) {
    const w = around(Array.from({ length: n }, () => polar(1 + s * e, t)), 1);
    assert.equal(turns(w.map((v) => mul(v, [1 / size(v) , 0])), [0, 0]), s < 0 ? n : 0);
    assert.ok(w.length < 30000, `${w.length}`);
  }
});
