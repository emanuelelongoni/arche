import { test } from "node:test";
import assert from "node:assert/strict";
import { along, alternating, climb, crossing, crossings, factors, lost, meets, partner, reach, remainders, solutions, step, twoSquares, way, type Multiple, type Point } from "../../components/study/hands/nt-squares/squares.ts";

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
test("finds the crossing that a circle meets", () => {
  for (let s = 0; s <= 2000; s++) {
    const c = crossing(s);
    assert.equal(!!c, twoSquares(s));
    if (c) assert.ok(c[0] >= c[1] && c[0] ** 2 + c[1] ** 2 === s);
  }
  assert.deepEqual([3, 9, 21, 73, 207, 231, 4389, 100947, 302841].map(lost), [7, 19, 11, 35, 63, 19, 27, 27, 31]);
  assert.deepEqual(factors(300), [[2, 2], [3, 1], [5, 2]]);
});
test("a diameter that is divisible by a chance lets it pass", () => {
  for (let m = 1; m < 1200; m += 2) for (let t = 3; t < 200; t += 4) if (m % t === 0) assert.equal(meets(m, t), null);
});
test("in twelve rows only the chances stay that the factors make safe", () => {
  const stay = (m: number) => Array.from({ length: 16 }, (_, i) => 4 * i + 3).filter((t) => Array.from({ length: 12 }, (_, i) => 2 * i + 1).every((c) => !meets(m * c, t)));
  assert.deepEqual(stay(207), [3, 15, 23, 27, 39, 51]);
  assert.deepEqual(stay(21), [3, 7, 15, 35, 39, 51, 63]);
  assert.ok(stay(209).includes(15) && meets(209 * 25, 15)); // luck for twelve rows
});
test("the last column hits at the latest at the chance that the proof names", () => {
  for (let m = 1; m < 4000; m += 2) {
    const { t } = climb(m, (m - 1) / 2);
    assert.ok((t + 1) / 4 <= Math.sqrt(2 * m - 2) + 1 + 1e-9 && lost(m) <= t);
  }
  assert.deepEqual(climb(207, 103), { y: 11, t: 71 });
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
