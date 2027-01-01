import { test as check } from "node:test";
import assert from "node:assert/strict";
import { home, measured, times, walk, written, type Pair } from "../../components/study/hands/set-complex/complex.ts";
import { coins, doubling, factor, faithful, last, partial } from "../../components/study/hands/ana-exp/growing.ts";
import { apply, factor as areas, opposite, product, same, shadow, type Point, type Table } from "../../components/study/hands/lin-plane/plane.ts";

check("the product decides if a sum of angles is a multiple of 45°", () => {
  const all: Pair[] = [];
  for (let x = 0; x <= 8; x++) for (let y = 0; y <= 5; y++) if (x || y) all.push([x, y]);
  let near = 0;
  for (const a of all) for (const b of all) for (const c of all) {
    const m = measured([a, b, c]);
    assert.equal(m.exact, Math.abs(m.sum - m.near) < 1e-9);
    if (m.close) near++;
  }
  assert.ok(near > 0);
  assert.deepEqual(measured([[1, 1], [2, 1], [3, 1]]).product, [0, 10]);
  assert.deepEqual(measured([[6, 5], [7, 4], [8, 3]]).product, [-1, 538]);
});

check("a walk is home after n / gcd(k, n) steps and not before", () => {
  for (let n = 2; n <= 16; n++)
    for (let k = 0; k <= n; k++) {
      const h = home(k, n);
      const w = walk((360 * k) / n, 3 * n).slice(1);
      const first = w.findIndex(([x, y]) => Math.hypot(x, y) < 1e-9);
      assert.equal(first, h ? h.steps - 1 : -1);
      if (h) assert.equal(h.rounds * n, h.steps * k);
    }
  assert.ok(walk((Math.atan2(4, 3) * 180) / Math.PI, 90).slice(1).every(([x, y]) => Math.hypot(x, y) > 0.01));
});

check("numbers as one writes them", () => {
  assert.deepEqual([[0, 0], [3, 0], [0, 1], [0, -2], [2, -1], [-1, 5]].map((p) => written(p as Pair)), ["0", "3", "i", "−2i", "2 − i", "−1 + 5i"]);
  assert.equal(written(times([0, 1], [0, 1])), "−1");
});

check("the broken-off sums follow the circle, longer with every term", () => {
  let before = 0;
  for (let n = 1; n <= 16; n++) {
    const till = faithful(n, 0.01);
    assert.ok(till >= before, `${n} terms`);
    before = till;
  }
  const [c, s] = partial(Math.PI / 9, 6);
  assert.ok(Math.abs(s - 0.34202027) < 5e-9 && Math.abs(c - Math.cos(Math.PI / 9)) < 1e-5);
});

check("imaginary interest: length and angle of the coin", () => {
  for (const t of [1, Math.PI, 2 * Math.PI])
    for (const n of [1, 2, 3, 8, 365]) {
      const [x, y] = coins(t, n)[n];
      const { length, angle } = last(t, n);
      assert.ok(Math.hypot(x - length * Math.cos(angle), y - length * Math.sin(angle)) < 1e-6 * length);
      assert.ok(length >= 1 && length <= Math.exp((t * t) / (2 * n)));
    }
  assert.deepEqual(coins(1, 2)[2], [0.75, 1]);
});

check("one measurement decides the factor", () => {
  for (const [x, y] of [[1, 2], [3, 4], [2, 0.25], [0.5, 8]]) assert.ok(Math.abs(factor(x, y) ** x - y) < 1e-9);
  assert.equal(doubling(2), 1);
  assert.equal(doubling(1), null);
});

check("a product of tables is one move after the other, and the factors for areas are multiplied", () => {
  const some: Table[] = [[2, -1, 1, 1], [0, -1, 1, 0], [-1, 0, 0, 1], [1, 0.5, 0, 1], [2, 1, 1, 0.5]];
  for (const s of some) for (const t of some) {
    for (const x of [[1, 0], [0, 1], [2, 3], [-1, 2.5]] as Point[]) assert.ok(apply(product(s, t), x).every((v, i) => Math.abs(v - apply(s, apply(t, x))[i]) < 1e-9));
    assert.ok(Math.abs(areas(product(s, t)) - areas(s) * areas(t)) < 1e-9);
  }
  assert.deepEqual(apply(some[0], [2, 3]), [1, 5]);
  const [turn, mirror] = [some[1], some[2]];
  assert.ok(opposite(product(turn, mirror), product(mirror, turn)) && !same(product(turn, mirror), product(mirror, turn)));
});

check("the shadow ends where the perpendicular meets the line", () => {
  for (const p of [[3, 2], [-1, 4], [1, 0]] as Point[]) for (const q of [[1, 5], [-2, 3], [6, -5]] as Point[]) {
    const s = shadow(p, q);
    const fall = [q[0] - s.t * p[0], q[1] - s.t * p[1]];
    assert.ok(Math.abs(fall[0] * p[0] + fall[1] * p[1]) < 1e-9);
    assert.ok(Math.abs(s.long * s.length - s.dot) < 1e-9);
  }
  assert.equal(shadow([3, 2], [-2, 3]).dot, 0);
});
