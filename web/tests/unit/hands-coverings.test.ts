import assert from "node:assert/strict";
import test from "node:test";
import { joined, letter, tight, word } from "../../components/study/hands/top-coverings/cube.ts";
import { once, rotate, twice, type V } from "../../components/study/hands/top-coverings/rotations.ts";
import { all, along, colour, cycles, exchange, onePiece, orbit, reduce, rollings, then } from "../../components/study/hands/top-coverings/shuffles.ts";
import { GROUPS, orbits, six } from "../../components/study/hands/top-coverings/six.ts";
import { WALKS, turns } from "../../components/study/hands/top-coverings/walks.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`);

test("the turns around both ends agree if a walk avoids the segment", () => {
  assert.deepEqual(WALKS.map((w) => [turns(w, 2), turns(w, -2)]), [[1, 1], [2, 2], [0, 0], [1, 0]]);
  for (const w of WALKS) {
    const crosses = Array.from({ length: 2000 }, (_, k) => [w.at(k / 2000), w.at((k + 1) / 2000)]).some(([p, q]) => p[1] * q[1] <= 0 && Math.abs(p[0]) <= 2);
    assert.equal(crosses, w.cuts, w.name);
  }
});

test("two full turns are pulled together with fixed ends, one turn is not closed above", () => {
  once(1).forEach((c, i) => near(c, [-1, 0, 0, 0][i]));
  for (let k = 0; k <= 10; k++) {
    const tau = (k * Math.PI) / 20;
    for (const s of [0, 1]) twice(tau, s).forEach((c, i) => near(c, [1, 0, 0, 0][i]));
    for (let j = 0; j <= 20; j++) near(Math.hypot(...twice(tau, j / 20)), 1);
  }
  // at the beginning it is the turn about the x-axis at double speed, at the end nothing is turned
  twice(0, 0.2).forEach((c, i) => near(c, once(0.4)[i]));
  twice(Math.PI / 2, 0.3).forEach((c, i) => near(c, [1, 0, 0, 0][i]));
  const v: V = [1, 2, 3];
  rotate(once(1), v).forEach((c, i) => near(c, v[i]));
  rotate(once(0.5), v).forEach((c, i) => near(c, [1, -2, -3][i]));
});

test("coverings of two rings with three sheets", () => {
  const S = all(3);
  assert.equal(S.length, 6);
  const pairs = S.flatMap((a) => S.map((b) => [a, b])).filter(onePiece);
  assert.equal(pairs.length, 26);
  assert.equal(pairs.filter((p) => exchange(p).length === 3).length, 8);
  assert.equal(pairs.filter((p) => exchange(p).length === 1).length, 18);
  assert.equal(cycles([1, 2, 0]), "(1 2 3)");
  assert.deepEqual(then([1, 0, 2], [0, 2, 1]), [2, 0, 1]);
});

test("lists of sheets hang together as often as there are shuffles", () => {
  const count = (a: number[], b: number[]) => orbit(a.map((_, i) => i), [(l) => along(l, a), (l) => along(l, b)], String).length;
  assert.deepEqual([count([1, 0, 2], [0, 2, 1]), count([1, 2, 0], [1, 2, 0]), count([1, 2, 0], [1, 0, 2])], [6, 3, 6]);
  // the numbers for four sheets, and the four of the drill
  assert.deepEqual([count([1, 2, 3, 0], [0, 1, 2, 3]), count([1, 2, 3, 0], [2, 1, 0, 3]), count([1, 2, 0, 3], [1, 0, 3, 2]), count([1, 0, 2, 3], [1, 2, 3, 0])], [4, 8, 12, 24]);
  assert.deepEqual([count([1, 0, 3, 2], [2, 3, 0, 1]), count([1, 0, 3, 2], [0, 2, 1, 3])], [4, 8]);
  assert.deepEqual([[[1, 2, 0], [0, 1, 2]], [[1, 2, 0], [1, 0, 2]], [[1, 2, 3, 0], [2, 3, 0, 1]], [[1, 0, 3, 2], [0, 2, 1, 3]]].map((g) => exchange(g).length), [3, 1, 4, 2]);
});

test("there are as many ways to roll up as the sum of the divisors", () => {
  assert.deepEqual([2, 3, 4, 5, 6].map((n) => rollings(n).length), [3, 4, 7, 6, 12]);
  for (const n of [2, 6]) {
    const pictures = rollings(n).map((way) => {
      const v = Array.from({ length: 144 }, (_, j) => colour(way, (j % 12) - 6, Math.floor(j / 12) - 6));
      for (let c = 0; c < n; c++) assert.equal(v.filter((x) => x === c).length, 144 / n);
      for (let x = -3; x < 3; x++) for (let y = -3; y < 3; y++) assert.equal(colour(way, x, y), colour(way, x + way.r, y + way.d));
      return v.map((x) => (x === v[78] ? 1 : 0)).join("");
    });
    assert.equal(new Set(pictures).size, pictures.length);
  }
});

test("the spider's word and its thread", () => {
  assert.deepEqual(reduce([1, 2, -2, -1, 1]), [1]);
  assert.equal([0, 1, 2, 3, 4, 5, 6, 7].flatMap((p) => joined(p).filter((q) => q > p && letter(p, q) === 0)).length, 7);
  assert.deepEqual(tight([0, 1, 5, 1, 0, 2]), [0, 2]);
  assert.deepEqual(word([0, 1, 3, 2, 0]), [1]);
  assert.deepEqual(word([0, 4, 5, 7, 6, 4, 0]), [2, 3, 4, 5]);
  assert.deepEqual(word([0, 1, 0]), []);
});

test("six points, and as many classes as the degree", () => {
  const w = ([x, y]: [number, number]) => {
    const [r, a] = [Math.hypot(x, y) ** 3, 3 * Math.atan2(y, x)];
    return [(r + 1 / r) * Math.cos(a), (r - 1 / r) * Math.sin(a)];
  };
  six().forEach((u) => w(u).forEach((c, i) => near(c, w(six()[0])[i])));
  assert.deepEqual(GROUPS.map((_, i) => orbits(i).length), [6, 3, 3, 3, 2, 1]);
  GROUPS.forEach((g, i) => orbits(i).forEach((o) => assert.equal(new Set(o).size, g.maps.length)));
});
