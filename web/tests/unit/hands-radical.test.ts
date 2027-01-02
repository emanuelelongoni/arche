import { test as check } from "node:test";
import assert from "node:assert/strict";
import { cube, cyclesOf, fromTwo, minus, MIRROR, mod, over, plus, quintic, SPLITS, sum3, times, turn, type C, cubes } from "../../components/study/hands/fld-radical/radical.ts";

const near = (a: C, b: C, e = 1e-6) => assert.ok(Math.hypot(a[0] - b[0], a[1] - b[1]) < e, `${a} ${b}`);

check("moving the roots round does not change the third power of the sum, and an exchange gives the other one", () => {
  const x: C[] = [[1.6, 0.4], [-1.2, 1], [-0.4, -1.4]];
  const u = cube(sum3(x));
  near(cube(sum3([x[1], x[2], x[0]])), u);
  near(cube(sum3([x[1], x[0], x[2]])), cube(sum3([x[0], x[2], x[1]])));
  assert.ok(Math.hypot(u[0] - cube(sum3([x[0], x[2], x[1]]))[0]) > 0.1);
});

check("the roots of x⁵ − 5x + t", () => {
  for (let t = -30; t <= 30; t++) {
    const z = quintic(t);
    for (const [a, b] of z) {
      const r = Math.hypot(a, b);
      const w = (Math.atan2(b, a) * 180) / Math.PI;
      near([r ** 5 * turn(5 * w)[0] - 5 * a + t, r ** 5 * turn(5 * w)[1] - 5 * b], [0, 0], Math.abs(t) === 4 ? 0.02 : 1e-6);
    }
    if (Math.abs(t) !== 4) assert.equal(z.filter((r) => !r[1]).length, Math.abs(t) < 4 ? 3 : 1);
  }
});

const number = (s: string, x: number) =>
  s
    .replace(/ · /g, "")
    .replace(/−/g, "-")
    .match(/\([^)]*\)²?|^x/g)!
    .reduce((m, f) => {
      const v = Function("x", `return ${f.replace(/²$/, "").replace(/x⁴/g, "x**4").replace(/x³/g, "x**3").replace(/x²/g, "x**2").replace(/(\d)x/g, "$1*x")}`)(x);
      return m * (f.endsWith(")²") ? v * v : v);
    }, 1);
check("the splittings that are shown", () => {
  for (const [n, s] of Object.entries(SPLITS)) for (const x of [2, 3, -5]) assert.equal(number(s, x), x ** 5 - 5 * x + Number(n));
  for (const [n, s] of Object.entries(MIRROR)) for (const x of [2, 3, -5]) assert.equal(number(s, x), x ** 5 - 5 * x - Number(n));
});

check("two images settle the map, and it fixes one place, none or all", () => {
  for (const p of [5, 7])
    for (let c = 0; c < p; c++)
      for (let d = 0; d < p; d++) {
        if (c === d) continue;
        const { a, b } = fromTwo(c, d, p);
        const f = (k: number) => mod(a * k + b, p);
        assert.deepEqual([f(0), f(1)], [c, d]);
        const still = cyclesOf(f, p).filter((r) => r.length === 1).length;
        assert.ok(still === p || still === (a === 1 ? 0 : 1));
      }
});

check("x to 1/(1 - x) is a turn by 240 degrees in the variable (x + ω)/(x + ω²)", () => {
  const right = (x: C) => over(plus(x, turn(120)), plus(x, turn(240)));
  for (const x of [[1.2, 1.4], [-2, 0.3], [3, 0]] as C[]) near(right(over([1, 0], minus([1, 0], x))), times(turn(240), right(x)));
});

check("the two third powers for three roots with the sum 0", () => {
  const steps = Array.from({ length: 9 }, (_, i) => (i - 4) / 2), say = (z: C) => z.map((t) => t.toFixed(1)).join();
  let equal = 0;
  for (const a of steps) for (const b of steps) for (const c of steps) for (const d of steps) {
    const x: C[] = [[a, b], [c, d], [-a - c, -b - d]], { pair, same } = cubes(x), direct = [cube(sum3(x)), cube(sum3([x[0], x[2], x[1]]))];
    direct.forEach((z, i) => assert.ok(Math.hypot(z[0] - pair[i][0], z[1] - pair[i][1]) < 1e-9));
    if (same) equal++, assert.equal(say(pair[0]), say(pair[1]));
  }
  assert.equal(equal, 129);
});
