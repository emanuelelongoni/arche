import { test as check } from "node:test";
import assert from "node:assert/strict";
import { between, CASES, cleared, common, middle, mod, strands, times, tower, trace, type M2, type Signs } from "../../components/study/hands/mod-glue/glue.ts";

check("the points on the way are the elements of finite order", () => {
  for (let m = 1; m <= 8; m++)
    for (let a = 0; a <= 8; a++) {
      const g = common(a, m);
      const byHand = Array.from({ length: m - 1 }, (_, i) => i + 1).filter((k) => (k * a) % m === 0);
      assert.deepEqual(between(a, m).map(([, k]) => k), byHand);
      for (const [n, k] of between(a, m)) assert.deepEqual([(g * n) % 1, g * n * m - g * k * a], [0, 0]);
    }
});

check("each point of the building lies on exactly one staircase", () => {
  for (const m of [4, 6, 8, 12])
    for (let a = 0; a < m; a++) {
      const all = strands(a, m, 3).flat();
      for (const { h, k } of all) assert.ok(Math.abs(mod(h - (k * a) / m + 0.5, 1) - 0.5) < 1e-9, `${m} ${a} ${h} ${k}`);
      const names = all.map(({ h, k }) => `${Math.round(h * m)} ${k}`);
      assert.equal(new Set(names).size, names.length);
      let n = 0;
      for (let k = 0; k < m; k++) for (let h = mod(a * k, m); h <= 3 * m; h += m) n++;
      assert.equal(names.length, n);
    }
});

check("the first two corners can be cleared with small whole numbers, and the third cannot", () => {
  const solve = (i: number) => {
    const { A, B, X } = CASES[i];
    const r = Array.from({ length: 19 }, (_, j) => j - 9);
    for (const a of r) for (const b of r) for (const c of r) for (const d of r) if (cleared(A, B, X, [a, b, c, d]).every((v) => v === 0)) return true;
    return false;
  };
  assert.deepEqual([0, 1, 2].map(solve), [true, true, false]);
  for (const { A, B, X, stays } of CASES)
    for (const { Z } of stays) {
      assert.deepEqual(times(Z, A), times(B, Z));
      const Y: M2 = [3, -1, 4, 2];
      assert.equal(trace(times(Z, X)), trace(times(Z, cleared(A, B, X, Y))));
    }
});

check("three signs and the groups with eight elements", () => {
  for (let i = 0; i < 8; i++) {
    const s = [i & 1, (i >> 1) & 1, i >> 2] as Signs;
    // elements a^r b^s z^t; count those of order two
    let two = 0;
    for (let r = 0; r < 2; r++) for (let q = 0; q < 2; q++) if ((r * s[0] + q * s[1] + r * q * s[2]) % 2 === 0) two += 2;
    assert.equal(two - 1, { "quaternion group": 1, "symmetries of a square": 5, "ℤ/4 ⊕ ℤ/2": 3, "ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2": 7 }[middle(s)]);
  }
});

check("no tower with both joints obeys the rule over the clock", () => {
  for (let v = 0; v < 4; v++) assert.equal(tower(true, v).upper, tower(true, v).four !== 0);
  assert.equal(tower(true, 1).name, "ℤ/8");
  assert.deepEqual([0, 1, 2, 3].map((v) => tower(false, v).upper), [false, false, true, true]);
});
