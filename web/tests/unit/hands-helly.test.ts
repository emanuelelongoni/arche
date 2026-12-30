import assert from "node:assert/strict";
import { test } from "node:test";
import { cross, good, nearest, relation, smallest, worst, type P } from "../../components/study/hands/geo-helly/small.ts";

/** Points with whole coordinates that look random and are always the same. */
let seed = 7;
const next = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
const cloud = (n: number, r: number): P[] => Array.from({ length: n }, () => [next(2 * r + 1) - r, next(2 * r + 1) - r]);
const near = (a: number, b: number) => Math.abs(a - b) < 1e-6;

test("four points always satisfy a relation with the sum zero", () => {
  const some = Array.from({ length: 4000 }, () => cloud(4, 2));
  for (const p of [...some, [[1, 1], [1, 1], [1, 1], [2, 2]] as P[], [[1, 1], [1, 1], [1, 1], [1, 1]] as P[]]) {
    const c = relation(p);
    assert.ok(c.some((x) => x));
    assert.ok(!c.reduce((a, x) => a + x, 0));
    for (const k of [0, 1]) assert.ok(!c.reduce((a, x, i) => a + x * p[i][k], 0));
  }
});

test("the smallest disc covers all points, and its centre is an average of points at its edge", () => {
  for (let i = 0; i < 1500; i++) {
    const p = cloud(5, 4);
    const { c, r, by, t } = smallest(p);
    const d = (q: P) => Math.hypot(q[0] - c[0], q[1] - c[1]);
    assert.ok(p.every((q) => d(q) <= r + 1e-6));
    assert.ok(by.every((k) => near(d(p[k]), r)) && t.every((x) => x > 0) && near(t.reduce((a, x) => a + x, 0), 1));
    for (const k of [0, 1]) assert.ok(near(by.reduce((a, j, m) => a + t[m] * p[j][k], 0), c[k]));
  }
});

test("every cloud of nine has a place with three in each half-plane, and the region of these places is found", () => {
  for (let i = 0; i < 200; i++) {
    const p = cloud(9, 6);
    const g = good(p, 3);
    assert.ok(g.length > 0);
    const m: P = [0, 1].map((k) => g.reduce((a, q) => a + q[k], 0) / g.length) as unknown as P;
    if (g.length > 2 && g.some((q) => Math.abs(cross(g[0], g[1], q)) > 0.5)) assert.ok(worst(m, p).n >= 3);
  }
});

test("the exchange of a free corner brings the triangle nearer to 0", () => {
  let done = 0;
  while (done < 500) {
    const s = [cloud(3, 5), cloud(3, 5), cloud(3, 5)] as [P, P, P][];
    if (!s.every((t) => cross(...t) && nearest(t).by.length === 3)) continue;
    let t = s.map((q) => q[0]) as [P, P, P];
    for (let step = 0; ; step++) {
      const { z, by } = nearest(t);
      if (Math.hypot(...z) < 1e-9) break;
      assert.ok(step < 27);
      const i = [0, 1, 2].find((k) => !by.includes(k))!;
      const y = s[i].find((q) => q[0] * z[0] + q[1] * z[1] <= 1e-9)!;
      const before = Math.hypot(...z);
      t = t.map((q, k) => (k === i ? y : q)) as [P, P, P];
      assert.ok(Math.hypot(...nearest(t).z) < before);
    }
    done++;
  }
});
