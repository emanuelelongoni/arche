import assert from "node:assert/strict";
import test from "node:test";
import { GROUPS, distinct, rename, sums, total, type Shares } from "../../components/study/hands/geo-affine/shares.ts";
import { across, beside, far, heightIsMedian, names, onLines, pairs, triangles, twice, type Point } from "../../components/study/hands/geo-motions/figures.ts";
import { before, det, lost, origin, returns, same, send, steps, trail, visible, type Pair, type Rule } from "../../components/study/hands/lin-dimension/rules.ts";
import { gcd } from "../../components/study/hands/numbers.ts";

const span = (n: number) => Array.from({ length: 2 * n + 1 }, (_, i) => i - n);
const box = (n: number) => span(n).flatMap((x) => span(n).map((y): Pair => [x, y]));
const rules = (n: number) => span(n).flatMap((a) => span(n).flatMap((b) => span(n).flatMap((c) => span(n).map((d): Rule => ({ a, b, c, d })))));

test("a rule on pairs: what is missed, compared with a list of what is reached", () => {
  // A pair that reaches a point of the small box in one step has entries of at most 2 · 3 · 2 = 12 if the determinant is not 0.
  for (const r of rules(3)) {
    const n = det(r);
    const reached = new Set(box(n ? 12 : 9).map((z) => send(r, z).join()));
    for (const y of box(2)) {
      assert.equal(steps(r, y) > 0, reached.has(y.join()), `${JSON.stringify(r)} ${y}`);
      assert.ok(same(send(r, send(r, y)), [(r.a + r.d) * send(r, y)[0] - n * y[0], (r.a + r.d) * send(r, y)[1] - n * y[1]]));
    }
    if (!n) {
      assert.ok(same(send(r, lost(r)), [0, 0]) && !same(lost(r), [0, 0]));
      continue;
    }
    for (const y of box(3)) {
      const { steps: k, start } = origin(r, y);
      if (start) {
        assert.equal(before(r, start), null);
        assert.ok(same(trail(r, start, k + 1)[k], y));
      } else {
        // One can go back for ever: thirty times is tried.
        let z: Pair | null = y;
        for (let i = 0; i < 30; i++) z = z && before(r, z);
        assert.ok(z);
      }
    }
  }
});

test("a rule with the determinant 0: how many steps, and whether the trail comes back", () => {
  for (const r of rules(2).filter((q) => !det(q)))
    for (const y of box(4)) {
      // In more than one step only multiples of an image can be reached, so a small box is enough.
      let now = box(9);
      let n = 0;
      while (n < 3 && (now = now.map((z) => send(r, z))).some((z) => same(z, y))) n++;
      assert.equal(Math.min(3, steps(r, y)), n, `${JSON.stringify(r)} ${y}`);
      const t = trail(r, y, 8).map(String);
      assert.equal(new Set(t).size < t.length, returns(r, y));
    }
});

test("the loaf: the renamings are a group, and the average is what it leaves alone", () => {
  for (const { all } of GROUPS)
    for (let x = -2; x < 15; x++)
      for (let y = -2; x + y <= 14; y++) {
        const s: Shares = [x, y, 12 - x - y];
        const c = total(all, s);
        assert.equal(c[0] + c[1] + c[2], 12 * all.length);
        const images = new Set(all.map((g) => rename(g, s).join()));
        assert.equal(images.size, distinct(all, s));
        for (const g of all) {
          assert.deepEqual(rename(g, c), c);
          for (const i of images) assert.ok(images.has(rename(g, i.split(",").map(Number) as Shares).join()));
        }
        if (all.length > 2) assert.equal(new Set(c).size, 1);
      }
});

test("the clock: the sums of equal shares", () => {
  for (let N = 1; N <= 12; N++)
    for (let M = 2; M <= 12; M++) {
      const all = Array.from({ length: M }, (_, s) => (N * s) % M);
      assert.deepEqual([...new Set(all)].sort((a, b) => a - b), sums(N, M));
      assert.equal(all.filter((e) => e === 1).length, gcd(N, M) === 1 ? 1 : 0);
    }
});

test("figures: which maps carry one to the other", () => {
  const t: Point[] = [[2, 2], [6, 2], [2, 5]];
  assert.deepEqual(triangles(t, [[0, 0], [0, 4], [3, 0]]), { distances: true, shapes: true, affine: true });
  assert.deepEqual(triangles(t, [[0, 0], [8, 0], [0, 6]]), { distances: false, shapes: true, affine: true });
  assert.deepEqual(triangles(t, [[0, 0], [3, 0], [0, 4]]), { distances: false, shapes: false, affine: true });
  assert.deepEqual(triangles(t, [[0, 0], [1, 1], [3, 3]]), { distances: false, shapes: false, affine: false });
  assert.deepEqual(pairs([[0, 0], [5, 0]], [[1, 1], [4, 5]]), { distances: true, shapes: true, affine: true });
  assert.deepEqual(onLines([[0, 0], [5, 0]], 0.5, [[1, 1], [4, 5]], 0.75), { distances: false, shapes: false, affine: false });
});

test("a height runs through the middle of a side exactly if the two sides beside it are equal", () => {
  const some = box(2).map(([x, y]): Point => [x, y]);
  for (const a of some) for (const b of some) for (const c of some) {
    const t = [a, b, c];
    if (!twice(t)) continue;
    for (let i = 0; i < 3; i++) {
      const [q, r] = [t[(i + 1) % 3], t[(i + 2) % 3]];
      const upright = (q[0] + r[0] - 2 * t[i][0]) * (r[0] - q[0]) + (q[1] + r[1] - 2 * t[i][1]) * (r[1] - q[1]) === 0;
      assert.equal(heightIsMedian(t, i), upright);
    }
  }
  assert.deepEqual(across([10, 10], [1, 1], [100, 50]), [[0, 0], [50, 50]]);
  assert.deepEqual(across([10, 10], [0, -3], [100, 50]).map((p) => p[1]).sort((x, y) => x - y), [0, 50]);
});

test("a trail that leaves the drawing and comes back is drawn up to the edge", () => {
  const r: Rule = { a: 1, b: 1, c: 1, d: -1 };
  const path = trail(r, [4, -3], 3);
  assert.deepEqual(path, [[4, -3], [1, 7], [8, -6]]);
  const [first, second] = [visible(path[0], path[1], 8.5, 6.5)![0], visible(path[1], path[2], 8.5, 6.5)![0]];
  assert.deepEqual(first[0], [4, -3]);
  assert.equal(first[1][1], 6.5);
  assert.equal(second[0][1], 6.5);
  assert.deepEqual(second[1], [8, -6]);
  assert.equal(visible([9, 0], [9, 5], 8.5, 6.5), null);
  assert.equal(visible([20, 0], [0, 20], 8.5, 6.5), null);
  assert.deepEqual(visible([-2, 1], [3, 1], 8.5, 6.5), [[[-2, 1], [3, 1]]]);
});

test("the handle beside a line and its name: inside the drawing, and never on P, on Q or on their names", () => {
  const spot = (x: number, y: number): Point => [(x + 0.5) * 40, (8.5 - y) * 40];
  const all = Array.from({ length: 99 }, (_, i): Point => [i % 11, Math.floor(i / 11)]);
  for (const a of all) {
    for (const b of all.filter((e) => e !== a)) {
      for (let i = -40; i <= 40; i++) {
        const [x, y] = [0, 1].map((k) => a[k] + (i / 4) * (b[k] - a[k]));
        if (x < 0 || x > 10 || y < 0 || y > 8) continue;
        const [p, q] = [spot(...a), spot(...b)];
        const h = beside(p, q, spot(x, y), [440, 360], 24);
        const [u, v] = [h.name[0], h.name[1] - 6];
        const said = `${a} ${b} ${i / 4}`;
        assert.ok(Math.min(h.x, 440 - h.x, h.y, 360 - h.y) >= -14 && Math.min(u, 440 - u) >= -13 && Math.min(v, 360 - v) >= -15, said);
        for (const e of [p, q]) {
          assert.ok(Math.hypot(e[0] - h.x, e[1] - h.y) > 43.9, said);
          assert.ok(Math.hypot(Math.max(0, Math.abs(e[0] - u) - 11), Math.max(0, Math.abs(e[1] - v) - 9)) >= 10.5, said);
          assert.ok(Math.abs(e[0] + h.off[0] - u) >= 20 || Math.abs(e[1] + h.off[1] - v) >= 15, said);
        }
      }
    }
  }
});

test("the names in the tool one-triangle: clear of the corners in a narrow triangle, and inside the drawing", () => {
  const box: Point = [460, 380];
  const xs = [30, 60, 130, 230, 330, 400, 430];
  const ys = [40, 70, 120, 190, 260, 310, 340];
  const all = xs.flatMap((x) => ys.map((y): Point => [x, y]));
  for (const a of all) {
    for (const b of all) {
      for (const c of all) {
        const t = [a, b, c];
        if (Math.abs(twice(t)) < 12000) continue;
        const lines = t.flatMap((p, i) => {
          const [q, r] = [t[(i + 1) % 3], t[(i + 2) % 3]];
          return [across(p, [(q[0] + r[0]) / 2 - p[0], (q[1] + r[1]) / 2 - p[1]], box), across(p, [r[1] - q[1], q[0] - r[0]], box)];
        });
        for (const [i, [u, y]] of names(t, box, 0, lines).entries()) {
          const v = y - 6;
          assert.ok(Math.min(u, 460 - u, v, 380 - v) > 12.99, t.join(" "));
          for (const [j, e] of t.entries()) {
            assert.ok(Math.hypot(Math.max(0, Math.abs(e[0] - u) - 11), Math.max(0, Math.abs(e[1] - v) - 9)) >= 10.5, t.join(" "));
            assert.ok(j === i || far([u, v], e) > 26.5 ** 2, t.join(" "));
          }
        }
      }
    }
  }
});

test("the names around a triangle, however thin it is: each at its own corner, and none on another corner or name", () => {
  const all = Array.from({ length: 99 }, (_, i): Point => [((i % 11) + 0.5) * 40, (8.5 - Math.floor(i / 11)) * 40]);
  for (const a of all.filter((_, i) => i % 9 === 0)) {
    for (const b of all.filter((e) => e !== a)) {
      for (const c of all.filter((e) => e !== a && e !== b)) {
        const t = [a, b, c];
        const m = names(t, [440, 360], 24).map(([x, y]): Point => [x, y - 6]);
        const said = t.join(" ");
        for (const [i, [u, v]] of m.entries()) {
          assert.ok(Math.min(u, 440 - u, v, 360 - v) > -13.01, said);
          for (const [j, e] of t.entries()) {
            assert.ok(Math.hypot(Math.max(0, Math.abs(e[0] - u) - 11), Math.max(0, Math.abs(e[1] - v) - 9)) >= 10.5, said);
            assert.ok(j === i || far([u, v], e) > 26.5 ** 2, said);
            assert.ok(j <= i || Math.abs(m[j][0] - u) >= 22 || Math.abs(m[j][1] - v) >= 18, said);
          }
        }
      }
    }
  }
});
