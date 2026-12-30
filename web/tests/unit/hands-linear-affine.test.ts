import assert from "node:assert/strict";
import { test } from "node:test";
import { PATTERNS, carries, cross, name, send, through, tick, vanishing, walk, type Vec } from "../../components/study/hands/grp-linear/small.ts";

test("the sums of columns that vanish are one less than a power of two, and as many squares of size three have none as there are invertible matrices", () => {
  const count: Record<number, number> = {};
  for (let k = 0; k < 512; k++) {
    const z = vanishing([0, 1, 2].map((i) => [0, 1, 2].map((j) => (k >> (3 * i + j)) & 1))).length;
    count[z] = (count[z] ?? 0) + 1;
  }
  assert.deepEqual(count, { 0: 168, 1: 294, 3: 49, 7: 1 });
});

test("the matrix through three lines carries each of them to its image", () => {
  const some: Vec[] = [[3, 1], [-1, 3], [1, 3], [0, 4], [4, 0], [-2, -5], [1, 1]];
  for (const p of some)
    for (const q of some)
      for (const r of some) {
        const m = through(p, q, r);
        const apart = cross(p, q) && cross(p, r) && cross(q, r);
        assert.equal(!!m, !!apart);
        if (!m) continue;
        assert.ok(m[0] * m[3] - m[1] * m[2]);
        assert.ok(!cross(send(m, [1, 0]), p) && !cross(send(m, [0, 1]), q) && !cross(send(m, [1, 1]), r));
      }
});

test("as many invertible matrices commute with a rule for three lamps as there are vectors that carry the space", () => {
  for (const rule of PATTERNS) {
    let n = 0;
    for (let k = 0; k < 512; k++) {
      const h = [0, 1, 2].map((i) => [0, 1, 2].map((j) => (k >> (3 * i + j)) & 1));
      if (vanishing(h).length) continue;
      const at = (v: number[]) => h.map((r) => r.reduce((a, x, j) => a + x * v[j], 0) % 2);
      if (PATTERNS.every((v) => name(at(tick(rule, v))) === name(tick(rule, at(v))))) n++;
    }
    assert.equal(n, PATTERNS.filter((v) => carries(rule, v)).length);
    assert.ok(carries(rule, [0, 0, 1]));
  }
  assert.deepEqual(walk([1, 1, 0], [0, 0, 1]).seen.map(name), ["001", "010", "101", "011", "111", "110", "100"]);
});
