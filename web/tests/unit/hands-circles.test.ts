import assert from "node:assert/strict";
import { test } from "node:test";
import { beads, coins, way, centre, circle, common, far, len, lifted, line, moved, packing, perpendicular, plus, prod, radius, ringOfSix, sent, shadow, times, touching, turnIn, type P, type V } from "../../components/study/hands/geo-circles/round.ts";

const near = (a: number, b: number) => assert.ok(Math.abs(a - b) < 1e-8, `${a} is not ${b}`);

test("an inversion of vectors is the inversion of points", () => {
  const image = turnIn(circle([1, -2], 3), circle([4, 1], 2));
  for (const p of [[6, 1], [4, 3], [2, 1]] as P[]) near(len([sent(p, [1, -2], 3)[0] - centre(image)[0], sent(p, [1, -2], 3)[1] - centre(image)[1]]), radius(image));
  near(prod(image, image), 1);
});
test("the chain between the large circle and the left half has the radii 1/(n² + 2)", () => {
  for (const n of [0, 1, 2, 3, 4, 5]) {
    const k = turnIn(circle([-1, 0], 1), circle([-0.25, n / 2], 0.25));
    near(radius(k), 1 / (n * n + 2));
    near(centre(k)[1], (2 * n) / (n * n + 2));
  }
});
test("four beads close the ring with 6, 1, 1, wherever one begins", () => {
  near(common(6, 1, 1)[0], 18 - 12 * Math.SQRT2);
  const { list, half } = beads(6, 1, 1, 4, 180);
  near(half, Math.PI / 4);
  assert.deepEqual(list.map((k) => Math.round(1000 * radius(k))), [2000, 2400, 3000, 2400]);
  for (const start of [0, 37, 200]) {
    const { list: b } = beads(6, 1, 1, 5, start);
    near(far(centre(b[0]), centre(b[4])), 0);
    for (const k of b) { near(len(centre(k)) + radius(k), 6); near(far(centre(k), [1, 0]), 1 + radius(k)); }
    near(far(centre(b[0]), centre(b[1])), radius(b[0]) + radius(b[1]));
  }
});
test("a circle and a line have the product h/s", () => near(Math.abs(prod(circle([0, 0], 5), line([0.6, 0.8], 3))), 0.6));
test("the packing has the curvatures of the text, and 78 is the first that is missing", () => {
  const first: [V, V, V, V] = [times(-1, circle([0, 0], 1)), circle([-0.5, 0], 0.5), circle([0.5, 0], 0.5), circle([0, 2 / 3], 1 / 3)];
  for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) near(prod(first[i], first[j]), -1);
  const found = new Set(packing(first, 90, 1 / 90.5).map((k) => Math.round(k[0])));
  const allowed = Array.from({ length: 90 }, (_, k) => k + 1).filter((k) => [2, 3, 6, 11].includes(k % 12));
  assert.deepEqual(allowed.filter((k) => !found.has(k)), [78]);
  assert.deepEqual([...found].filter((k) => k > 0 && ![2, 3, 6, 11].includes(k % 12)), []);
});
test("both places next to three circles that touch", () => {
  const three: [V, V, V] = [times(-1, circle([0, 0], 1)), circle([-0.5, 0], 0.5), circle([0, 2 / 3], 1 / 3)];
  const n = plus(plus(three[0], three[1]), three[2]);
  const d = perpendicular(...three);
  assert.deepEqual([2, -2].map((t) => Math.round(plus(n, d, t)[0])).sort(), [2, 6]);
});
test("six balls around 1, 1, 1/12 have the radii of the text, and neighbours touch", () => {
  const { rows } = ringOfSix(1, 1, 1 / 12, 0);
  assert.deepEqual(rows.map((x) => Math.round(x.k * 1e6) / 1e6), [24, 19, 9, 4, 9, 19]);
  const { rows: r } = ringOfSix(1, 0.5, 0.25, 17);
  const d = r.map((x, j) => { const y = r[(j + 1) % 6]; return Math.hypot(...x.w.map((q, i) => q / x.k - y.w[i] / y.k)) - Math.abs(1 / x.k + 1 / y.k); });
  d.forEach((x) => near(x, 0));
  for (const turn of [0, 10, 30, 45]) assert.ok(ringOfSix(1, 1, 1, turn).rows.some((x) => x.k < 1e-9));
});
test("the globe: opposite points, and 3 is home after four steps", () => {
  const m = [[1, 0], [1, 0], [-1, 0], [1, 0]] as const;
  let z: P | null = [3, 0];
  const seen = [0, 1, 2, 3].map(() => (z = moved(m, z))![0]);
  [-2, -1 / 3, 1 / 2, 3].forEach((x, i) => near(seen[i], x));
  const [x, y, t] = lifted([1.5, -2]);
  const w = shadow([-x, -y, -t])!;
  near(w[0], -1.5 / 6.25);
  near(w[1], 2 / 6.25);
});
test("whole numbers come home after 2, 3, 4 or 6 steps", () => {
  for (const [m, n] of [[[-1, 0, 0, 1], 2], [[0, 1, -1, 1], 3], [[1, 1, -1, 1], 4], [[2, 1, -1, 1], 6]] as const) {
    const w = way(m, [3, 1], n).map(String);
    assert.equal(w[n], w[0]);
    assert.equal(new Set(w).size, n);
  }
});
test("eight circles touch the three coins, and two remain when they are pushed together", () => {
  const signs = [[1, 1, 1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]];
  const radii = signs.flatMap((e) => touching(coins(0), [1, 1, 1], e).map((x) => x.rho));
  const s = Math.SQRT2;
  const want = [2 * s - 1, 2 * s + 1, 3 * s + 2, 3 * s - 2, ...Array(4).fill(Math.sqrt(28 / 3))].sort();
  radii.map(Math.abs).sort().forEach((x, i) => near(x, want[i]));
  for (const { x, rho } of touching(coins(0.4), [1, 1, 1], signs[1])) coins(0.4).forEach((c, i) => near(far(c, x), Math.abs(rho + signs[1][i])));
  signs.slice(1).forEach((e, i) => touching(coins(1), [1, 1, 1], e).forEach(({ x }) => assert.ok(far(x, coins(1)[i]) < 1e-5)));
  assert.deepEqual(touching([[2, 0], [-2, 0], [0, 0.1]], [1, 1, 0.5], [1, 1, 1]).map((x) => Math.round(x.rho * 300)).sort(), [1260, 790]);
});
