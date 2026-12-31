import { test as check } from "node:test";
import assert from "node:assert/strict";
import { home, measured, times, walk, written, type Pair } from "../../components/study/hands/set-complex/complex.ts";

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
