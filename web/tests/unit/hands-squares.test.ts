import { test } from "node:test";
import assert from "node:assert/strict";
import { along, alternating, crossings, factors, neighbours, partner, reach, remainders, solutions, step, twoSquares, way, type Multiple, type Point } from "../../components/study/hands/nt-squares/squares.ts";

const down = (v: Multiple) => {
  const all = [v];
  while (v.m > 1 && all.length < 20) all.push((v = step(v, v.x.map((x) => remainders(x, v.m)[0]))));
  return all;
};
const right = ({ m, p, x }: Multiple) => x.reduce((s, v) => s + v * v, 0) === m * p;

test("comes down from a multiple to the prime", () => {
  const lines = down({ m: 130, p: 773, x: [317, 1] });
  assert.deepEqual(lines.map((v) => v.m), [130, 25, 5, 1]);
  assert.deepEqual(lines.map((v) => v.x), [[317, 1], [139, 2], [61, 12], [17, 22]]);
  for (const v of [{ m: 218, p: 1009, x: [469, 1] }, { m: 1066, p: 10037, x: [3271, 1] }, { m: 6, p: 31, x: [4, 13, 1, 0] }, { m: 2, p: 79, x: [6, 11, 1, 0] }, { m: 26, p: 103, x: [51, 8, 3, 2] }]) {
    const all = down(v);
    assert.ok(all.every(right));
    assert.equal(all.at(-1)!.m, 1);
  }
});
test("stays where it is, if the number is not a prime", () => {
  assert.ok(down({ m: 4, p: 12, x: [6, 2, 2, 2] }).every((v) => v.m === 4 && right(v)));
});
test("finds the empty rings", () => {
  const rings = neighbours(75 * 75);
  assert.deepEqual(rings.slice(0, 4), [[0, 1], [1, 2], [2, 4], [4, 5]].map(([from, to]) => ({ from, to })));
  const records = rings.filter(({ from, to }, i) => rings.slice(0, i).every((g) => g.to - g.from < to - from));
  assert.deepEqual(records.slice(-2), [{ from: 1493, to: 1508 }, { from: 5165, to: 5184 }]);
  assert.equal(rings.findLast(({ from, to }) => Math.sqrt(to) - Math.sqrt(from) >= 0.1)?.from, 5165);
  assert.deepEqual(factors(300), [[2, 2], [3, 1], [5, 2]]);
});
test("reaches all points of a circle", () => {
  const primes = [{ p: 5, of: [2, 1] as [number, number], often: 2 }, { p: 13, of: [3, 2] as [number, number], often: 1 }];
  const all = [0, 1, 2].flatMap((a) => [0, 1].flatMap((b) => [0, 1, 2, 3].map((t) => way(primes, [a, b], t))));
  assert.ok(all.every(([x, y]) => x * x + y * y === 325));
  assert.equal(new Set(all.map(String)).size, 24);
});
test("counts the crossings of a disc twice", () => {
  for (let r = 1; r <= 30; r++) assert.equal(crossings(r), 4 * alternating(r * r, r * r));
  assert.equal(crossings(10), 316);
});
test("the square of the distance is next / t, also next to 0 and to 1", () => {
  assert.equal(along({ x: 10579, y: -21622, t: 10765 }, [1, -2], 5).next, 4);
  assert.equal(along({ x: -5953, y: -7002, t: 2549 }, [-3, -2], 13).next, 2548);
});

test("follows a line to a second point", () => {
  assert.deepEqual(along({ x: 11, y: 2, t: 5 }, [2, 0], 5), { to: { x: 1, y: -2, t: 1 }, next: 1 });
  assert.deepEqual(along({ x: 61, y: 6, t: 17 }, [4, 0], 13), { to: { x: -1, y: 18, t: 5 }, next: 5 });
  let p: Point = { x: 239, y: 123, t: 85 };
  for (let i = 0; i < 9 && p.t > 1; i++) p = along(p, [Math.round(p.x / p.t), Math.round(p.y / p.t)], 10).to;
  assert.equal(p.t, 1);
});
test("joins the solutions in pairs", () => {
  assert.equal(solutions(7).length, 10);
  for (let u = 1; u < 60; u += 2) {
    const all = solutions(u);
    for (const s of all) {
      const t = partner(s);
      assert.ok(all.some((v) => String(v) === String(t)) && String(partner(t)) === String(s) && (s[0] + t[0]) % 2 === 1);
    }
  }
});
test("measures a cell of four dimensions", () => {
  assert.deepEqual(reach([0.5, 0.5, 0.5, 0.5]), { corner: 1, middle: 0 });
  let far = 0;
  for (let i = 0; i <= 1e4; i++) {
    const { corner, middle } = reach([i % 10, ((i / 10) | 0) % 10, ((i / 100) | 0) % 10, ((i / 1000) | 0) % 10].map((v) => v / 10));
    far = Math.max(far, Math.min(corner, middle));
  }
  assert.ok(Math.abs(far - Math.SQRT1_2) < 1e-9);
});
