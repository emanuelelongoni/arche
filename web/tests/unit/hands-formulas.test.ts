import assert from "node:assert/strict";
import { test } from "node:test";
import { mul, size, sub, type Point } from "../../components/study/hands/ana-complex/loops.ts";
import { back, commutator, CROSSES, formula, FOUR, go, HOME, loop, places, roots, rounds, same, SIXTEEN, type Crossing, type Trip } from "../../components/study/hands/fld-formula/round.ts";

const run = (w: readonly Crossing[]) => w.reduce(loop, HOME);
const LOOPS: Crossing[] = [0, 1, 2, 3].flatMap((k): Crossing[] => [[k, 1], [k, -1]]);
const f = (x: Point, t: Point): Point => {
  const x4 = mul(mul(x, x), mul(x, x));
  const p = sub(mul(x4, x), [5 * x[0], 5 * x[1]]);
  return [p[0] + t[0], p[1] + t[1]];
};
/** The same functions, continued in tiny steps by nearness only: nothing of the cuts is used. */
function follow(way: Point[]) {
  let x = roots(HOME);
  let u = formula(HOME);
  const c = mul([1, 0], formula(HOME)[0]);
  assert.ok(same(c, [1, 0]));
  const near = (z: Point, w: Point): Point => (z[0] * w[0] + z[1] * w[1] < 0 ? [-z[0], -z[1]] : z);
  const over = (p: Point, q: Point): Point => mul(p, [q[0] / (q[0] ** 2 + q[1] ** 2), -q[1] / (q[0] ** 2 + q[1] ** 2)]);
  const root = (z: Point): Point => [Math.sqrt((size(z) + z[0]) / 2), (z[1] < 0 ? -1 : 1) * Math.sqrt(Math.max(0, (size(z) - z[0]) / 2))];
  const C = root([1, -1]);
  for (let i = 1; i < way.length; i++) {
    const [p, q] = [way[i - 1], way[i]];
    const N = 1500;
    for (let j = 1; j <= N; j++) {
      const at = (s: number): Point => [p[0] + (s / N) * (q[0] - p[0]), p[1] + (s / N) * (q[1] - p[1])];
      const [t, mid] = [at(j), at(j - 0.5)];
      const dt = sub(t, at(j - 1));
      x = x.map((z) => {
        for (let n = 0; n < 5; n++) {
          const z4 = mul(mul(z, z), mul(z, z));
          z = sub(z, over(f(z, t), [5 * z4[0] - 5, 5 * z4[1]]));
        }
        return z;
      });
      const one = near(root(sub([1, 0], [t[0] / 4, t[1] / 4])), u[0]);
      const m4 = mul(mul(mid, mid), mul(mid, mid));
      const dl = over(dt, sub(mid, CROSSES[1]));
      const di = over([256 * dt[0], 256 * dt[1]], [256 - m4[0], -m4[1]]);
      u = [one, [u[1][0] + dl[0], u[1][1] + dl[1]], [u[2][0] + di[0], u[2][1] + di[1]], near(root(sub([1, 0], over(one, C))), u[3])];
    }
  }
  return { x, u };
}
const close = (a: Point[], b: Point[], e: number, what: string) => a.forEach((p, i) => assert.ok(size(sub(p, b[i])) < e, `${what}, line ${i}: ${p} and ${b[i]}`));

test("the values that the plate shows are those that one gets by following", () => {
  const ways: Point[][] = [
    [[0, 0], [3, -2], [6, -1], [5, 3], [1, 5], [-1, 5], [-2, 1], [1, 1]],
    [[0, 0], [1, 5], [5, 5], [5, -5], [-1, -5], [-6, 0.5], [-2, 5], [2, 4.5], [0, 0]],
    [[0, 0], [2, 3], [-1, 6], [-1, 2], [3, 1], [6, 1], [6, -1], [0.5, -0.5], [2, 5], [-0.5, 4.5], [0, 0]],
  ];
  for (const way of ways) {
    const end = way.slice(1).reduce(go, HOME);
    const { x, u } = follow(way);
    close(roots(end), x, 1e-6, "roots");
    close(formula(end), u, 1e-3, "formula");
  }
});

test("a loop exchanges the middle root with one other, and back is the way back", () => {
  for (const c of LOOPS) {
    const p = places(run([c]).word);
    assert.deepEqual(p, [0, 1, 2, 3, 4].map((i) => (i === 0 ? c[0] + 1 : i === c[0] + 1 ? 0 : i)));
    assert.deepEqual(run([c, ...back([c])]).word, []);
    assert.equal(rounds(run([c]).word)[c[0]], c[1]);
  }
});

test("after four pieces the first three lines are home, for any two trips", () => {
  const trips = LOOPS.flatMap((a) => LOOPS.map((b): Crossing[] => [a, b]));
  for (const a of trips.slice(0, 24)) for (const b of trips.slice(20, 50)) close(formula(run(commutator(a, b))).slice(0, 3), formula(HOME).slice(0, 3), 1e-9, "first layer");
});

test("four pieces move the second layer, sixteen bring it home, and the roots have still moved", () => {
  const four = run(FOUR);
  const start = formula(HOME)[3];
  assert.ok(same(formula(four)[3], [-start[0], -start[1]]));
  const moved = (t: Trip) => places(t.word).filter((p, i) => p !== i).length;
  assert.equal(moved(four), 3);
  const all = run(SIXTEEN);
  close(formula(all), formula(HOME), 1e-9, "all lines");
  assert.equal(moved(all), 3);
});

test("t cannot be pulled through a cross, and a point on a cut is on one side of it", () => {
  assert.ok(go(go(HOME, [3, 0]), [5, 0]).hit);
  assert.ok(go(HOME, [4, 0]).hit);
  assert.ok(go(go(HOME, [3, 1]), [5, -1]).hit);
  const up = [[5, -1], [5, 0], [5, 1]].reduce((t, p) => go(t, p as Point), HOME);
  assert.deepEqual(up.word, [[0, 1]]);
  const down = [[5, 1], [5, 0], [5, -1]].reduce((t, p) => go(t, p as Point), HOME);
  assert.deepEqual(down.word, [[0, -1]]);
  const on = go(go(HOME, [5, -1]), [5, 0]);
  const { x } = follow([[0, 0], [5, -1], [5, 0]]);
  close(roots(on), x, 1e-4, "on the cut");
});
