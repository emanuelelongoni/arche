import assert from "node:assert/strict";
import test from "node:test";
import { inverse, net, said, size, times, within, type Two } from "../../components/study/hands/fld-extensions/pressing.ts";

const range = (m: number) => Array.from({ length: 2 * m + 1 }, (_, i) => i - m);
const all = range(4).flatMap((x) => range(4).map((y): Two => [x, y]));

test("pressed flat: a number other than 0 loses something exactly if d is a square, and its multiples miss 1", () => {
  for (const d of range(9)) {
    const lost = all.filter((a) => (a[0] || a[1]) && range(9).some((p) => range(36).some((q) => (p || q) && times(d, a, [p, q]).every((n) => !n))));
    assert.equal(lost.length > 0, [0, 1, 4, 9].includes(d), `${d}`);
    for (const a of all) {
      const flat = lost.some((b) => b[0] === a[0] && b[1] === a[1]);
      assert.equal(size(d, a) === 0, flat || (!a[0] && !a[1]));
      const inv = inverse(d, a);
      if (inv) {
        assert.ok(inv.under > 0);
        assert.deepEqual(times(d, a, inv.top).map((n) => n + 0), [inv.under, 0]);
      }
      // Both images of the basis lie on the line through a, and 1 does not.
      if (flat) {
        const as = times(d, a, [0, 1]);
        assert.equal(a[0] * as[1] - a[1] * as[0], 0);
        assert.notEqual(a[1], 0);
      }
    }
  }
});

test("the slanted net: every point of it in the box lies on two lines that are drawn", () => {
  const on = ([[p, q], [r, s]]: [Two, Two], [x, y]: Two) => Math.abs((r - p) * (y - q) - (s - q) * (x - p)) < 1e-6 * Math.hypot(r - p, s - q);
  for (const [d, a] of [[2, [1, 1]], [2, [3, 2]], [-1, [1, 1]], [8, [3, 1]], [3, [0, 2]]] as [number, Two][]) {
    const lines = net(d, a, 7.5, 6.5);
    for (const v of range(6).flatMap((x) => range(6).map((y) => times(d, a, [x, y])))) if (Math.abs(v[0]) < 7.5 && Math.abs(v[1]) < 6.5) assert.equal(lines.filter((l) => on(l, v)).length, 2);
  }
  assert.equal(within([0, 9], [1, 0], 7, 6), null);
});

test("a number x + ys as one writes it", () => {
  assert.deepEqual(([[0, 0], [1, 1], [-1, -2], [0, -1], [3, 0], [-3, 4]] as Two[]).map(said), ["0", "1 + s", "−1 − 2s", "−s", "3", "−3 + 4s"]);
});
