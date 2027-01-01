import { test as check } from "node:test";
import assert from "node:assert/strict";
import { centre, home, lead, load, measured, times, walk, written, type Pair } from "../../components/study/hands/set-complex/complex.ts";
import { cloud, coins, doubling, exp, factor, faithful, last, partial, places, retreat } from "../../components/study/hands/ana-exp/growing.ts";
import { apply, factor as areas, flatBetween, opposite, product, same, shadow, type Point, type Table } from "../../components/study/hands/lin-plane/plane.ts";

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

check("the corners of a walk lie on one circle round the centre", () => {
  for (const turn of [45, 72, 144, 180, 200, (Math.atan2(4, 3) * 180) / Math.PI]) {
    const [x, y] = centre(turn)!;
    for (const [p, q] of walk(turn, 30)) assert.ok(Math.abs(Math.hypot(p - x, q - y) - Math.hypot(x, y)) < 1e-9);
  }
  assert.equal(centre(0), null);
  assert.ok(Math.abs(centre((Math.atan2(4, 3) * 180) / Math.PI)![1] - 1) < 1e-12);
});

check("each flag has its address on the paper of 2 + i", () => {
  assert.ok(lead([5, 10], [2, 1], [0, 5]) && lead([-5, 10], [2, 1], [-4, 3]) && lead([2, -1], [2, 1], [1, 0]));
  assert.ok(!lead([2, 1], [2, 1], [1, 0]));
});

check("which numbers of tubes can be balanced, and nothing is nearly balanced", () => {
  for (const [n, sizes] of [[12, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12]], [10, [2, 4, 5, 6, 8, 10]], [7, [7]]] as [number, number[]][]) {
    const found = new Set<number>();
    for (let set = 1; set < 1 << n; set++) {
      const places = Array.from({ length: n }, (_, k) => k).filter((k) => set & (1 << k));
      const { sum, balanced } = load(places, n);
      if (balanced) found.add(places.length);
      else assert.ok(Math.hypot(...sum) > 0.1);
    }
    assert.deepEqual([...found].sort((a, b) => a - b), sizes);
  }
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

check("one claim for the area after root 2 days never retreats", () => {
  const good = (N: number, seen = 1e9) => Array.from({ length: 801 }, (_, i) => (200 + i) / 200).filter((b) => !retreat(cloud(b, N).filter((p) => p[1] <= seen)));
  for (let N = 9; N <= 12; N++) assert.deepEqual([good(N), good(N, 9.2)], [[2.665], [2.665]]);
  assert.deepEqual([good(20, 9.2), good(50, 9.2)], [[2.665], []]);
  assert.ok(good(3).length > 20);
  for (let N = 1; N <= 12; N++) assert.equal(retreat(cloud(2 ** Math.SQRT2, N)), null);
  const [early, late] = retreat(cloud(3, 3))!;
  assert.ok(early[0] < late[0] && early[1] > late[1]);
});

check("all places of one value stand 2π apart", () => {
  for (const [length, angle, n] of [[1, Math.PI, 4], [1, 0, 3], [1, Math.PI / 2, 3], [2, Math.PI, 4]]) {
    const all = places(length, angle, 10);
    assert.equal(all.length, n);
    for (const z of all) assert.ok(Math.hypot(exp(z)[0] - length * Math.cos(angle), exp(z)[1] - length * Math.sin(angle)) < 1e-9);
  }
  assert.ok(faithful(19, 0.01) < 2 * Math.PI && faithful(20, 0.01) > 2 * Math.PI);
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

check("between two tables of different sign lies a flat one, and only multiples of the table that does nothing pass all tests of the board", () => {
  const flat = flatBetween([1, 0, 0, 1], [-1, 0, 0, 1])!;
  assert.ok(Math.abs(areas(flat)) < 1e-9);
  assert.ok(Math.abs(areas(flatBetween([2, -1, 1, 1], [2, 1, 1, -0.5])!)) < 1e-9);
  assert.equal(flatBetween([2, -1, 1, 1], [1, 0, 0, 1]), null);
  const moves: Table[] = [[0, -1, 1, 0], [-1, 0, 0, -1], [-1, 0, 0, 1], [2, 0, 0, 1], [1, 0.5, 0, 1], [1.5, 0, 0, 1.5]];
  const free = moves.map((s) => moves.filter((t) => same(product(s, t), product(t, s))).length);
  assert.deepEqual(free, [3, 6, 4, 4, 3, 6]);
  const ring: Table = [0, -1, 1, -1];
  assert.ok(same(product(ring, product(ring, ring)), [1, 0, 0, 1]));
});
