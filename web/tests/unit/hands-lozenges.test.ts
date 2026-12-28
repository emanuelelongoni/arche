import assert from "node:assert/strict";
import test from "node:test";
import { census, curve, draw, howMany, lozenges, products, shares, slack, type Sides } from "../../components/study/hands/comb-lozenges/walkers.ts";

const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);

/** All families of walkers, by trying every step. */
function every([a, b, c]: Sides): number[][][] {
  const start = Array.from({ length: c }, (_, i) => i);
  let all = [[start]];
  for (let t = 0; t < a + b; t++)
    all = all.flatMap((w) =>
      Array.from({ length: 2 ** c }, (_, k) => w[t].map((x, i) => x + ((k >> i) & 1)))
        .filter((r) => r.every((x, i) => !i || x > r[i - 1]))
        .map((r) => [...w, r]),
    );
  return all.filter((w) => w[a + b].every((x, i) => x === a + i));
}

test("the number of tilings, and each tiling covers the hexagon once with ab + bc + ca lozenges", () => {
  for (const s of [[1, 1, 1], [2, 2, 2], [3, 1, 2], [1, 3, 2], [2, 3, 3]] as Sides[]) {
    const [a, b, c] = s;
    const all = every(s);
    assert.equal(BigInt(all.length), howMany(s));
    for (const w of all) {
      const z = lozenges(s, w);
      assert.deepEqual([0, 1, 2].map((k) => z.filter((l) => l.kind === k).length), [a * b, a * c, b * c]);
      // Each lozenge is two triangles, named by the sum of their corners. None may come twice.
      const half = z.flatMap(({ kind, corners: [p, q, r, o] }) => (kind === 1 ? [[p, q, o], [q, r, o]] : [[p, q, r], [p, r, o]]));
      const names = half.map((h) => [0, 1].map((i) => h.reduce((sum, v) => sum + v[i], 0)).join());
      assert.equal(new Set(names).size, 2 * (a * b + b * c + c * a));
    }
  }
  assert.equal(howMany([20, 20, 20]).toString().length, 137);
});

test("each of the twenty tilings of the smallest interesting hexagon is drawn about equally often", () => {
  const seen = new Map<string, number>();
  for (let i = 0; i < 8000; i++) {
    const k = JSON.stringify(draw([2, 2, 2], i));
    seen.set(k, (seen.get(k) ?? 0) + 1);
  }
  assert.equal(seen.size, 20);
  const chi = [...seen.values()].reduce((sum, v) => sum + (v - 400) ** 2 / 400, 0);
  assert.ok(chi < 43.8, `${chi}`); // exceeded with the chance 0.001 for 19 degrees of freedom
});

test("the proportions are the angles of the triangle, and the curve is where it breaks", () => {
  const s: Sides = [3, 1, 4];
  for (let t = 0.1; t < 4; t += 0.2)
    for (let x = Math.max(0, t - 1) + 0.05; x < Math.min(7, t + 4); x += 0.2) {
      const u = products(s, [t, x]);
      if (Math.min(...u) <= 1e-9) continue;
      const p = shares(u);
      near(p[0] + p[1] + p[2], 1, 1e-6);
      const long = Math.max(...u.map(Math.sqrt));
      const sum = u.map(Math.sqrt).reduce((v, w) => v + w, 0);
      assert.equal(slack(u) > 0, long < sum - long);
    }
  for (const q of curve(s)) near(slack(products(s, q)), 0, 1e-9);
  near(slack(products(s, [0, 1])), 0); // it touches the left side at the height bc/(a + b)
  near(shares([143, 80, 63])[0], 0.5);
});

test("the regular hexagon: 3(1 − r²), the inscribed circle, and the shares on two ways out", () => {
  const R = Math.sqrt(3) / 2;
  const at = (x: number, y: number): [number, number] => [1 + x / R / (2 / Math.sqrt(3)), 1 + y / (2 / Math.sqrt(3)) + x / R / (2 / Math.sqrt(3)) / 2];
  const u = (x: number, y: number) => products([1, 1, 1], at(x, y));
  for (const [x, y] of [[0, 0], [0.3, 0.2], [-0.5, 0.7], [0.9, 0.3], [0, 1.1]]) near(slack(u(x, y)), 3 * (1 - x * x - y * y));
  for (const r of [0.2, 0.5, 0.9]) {
    near(shares(u(r, 0))[0], Math.acos((2 + r * r) / (4 - r * r)) / Math.PI);
    near(shares(u(0, r))[0], Math.acos(1 - 2 / (4 - 3 * r * r)) / Math.PI);
  }
  near(shares(u(0, Math.sqrt(2 / 3)))[0], 0.5);
});

test("a drawn tiling: nearly every lozenge outside of the curve lies as its corner wants it", () => {
  for (const s of [[12, 12, 12], [6, 14, 10], [16, 16, 16]] as Sides[]) {
    const { outside, fit, inside } = census(s, lozenges(s, draw(s, 1)));
    assert.equal(outside + inside[0] + inside[1] + inside[2], s[0] * s[1] + s[1] * s[2] + s[2] * s[0]);
    assert.ok(fit > 0.75 * outside, `${fit} of ${outside}`);
  }
});
