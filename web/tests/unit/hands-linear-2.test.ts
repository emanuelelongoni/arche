import assert from "node:assert/strict";
import test from "node:test";
import { area, plus, slide, type P2 } from "../../components/study/hands/lin-det/areas.ts";
import { black, flip, kasteleyn, shape, sign as parity, termOf, tilings, twin, ways, W } from "../../components/study/hands/lin-det/pairings.ts";
import { PICKS, sign, total, way } from "../../components/study/hands/lin-det/terms.ts";
import { differences, through, value } from "../../components/study/hands/lin-det/through.ts";
import { clock, column, mod, reach } from "../../components/study/hands/lin-det/whole.ts";
import { send } from "../../components/study/hands/lin-det/areas.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const all = <T,>(n: number, from: T[]): T[][] => (n ? all(n - 1, from).flatMap((l) => from.map((x) => [...l, x])) : [[]]);
const some = (l: unknown[], step: number) => l.filter((_, i) => i % step === 0);

test("a slide keeps the area, stays on its line, and stops where the side is upright or flat", () => {
  for (const [a, b, c, d, x, y] of some(all(6, [-3, -1, 0, 2]), 5) as number[][]) {
    const [v, w]: P2[] = [[a, b], [c, d]];
    const to = slide(v, w, [x, y], 0.2, 5);
    assert.ok(Math.abs(area(to, w) - area(v, w)) < 1e-9);
    assert.ok(Math.abs(area(plus(to, v, -1), w)) < 1e-9);
  }
  assert.deepEqual(slide([1, 2], [3, 1], [0.05, 1.7], 0.2, 5).map((x) => Math.round(x * 1e6) / 1e6), [0, 1.666667]);
});

test("the 27 terms add up to the determinant, and the signs belong to the orders", () => {
  assert.equal(PICKS.filter((p) => sign(p)).length, 6);
  for (const p of PICKS.filter((q) => sign(q))) {
    assert.equal(sign(p), parity(p));
    assert.deepEqual(way(p).at(-1), [0, 1, 2]);
  }
  for (const m of some(all(9, [-2, 0, 1]), 31) as number[][]) {
    const [u, v, w] = [m.slice(0, 3), m.slice(3, 6), m.slice(6)];
    const cross = [v[1] * w[2] - v[2] * w[1], v[2] * w[0] - v[0] * w[2], v[0] * w[1] - v[1] * w[0]];
    assert.equal(total([u, v, w]), u[0] * cross[0] + u[1] * cross[1] + u[2] * cross[2] || 0);
  }
});

test("right sides that whole numbers reach, against all small sums", () => {
  const wide = upTo(61).map((i) => i - 30);
  for (const [a, b, c, d] of some(all(4, [-4, -3, -1, 0, 2, 4]), 7) as number[][]) {
    const sums = new Set(wide.flatMap((x) => wide.map((y) => [x * a + y * c, x * b + y * d].join())));
    let hits = 0;
    for (const x of upTo(9)) for (const y of upTo(9)) {
      const to: P2 = [x - 4, y - 4];
      const r = reach([a, b], [c, d], to);
      assert.equal(!!r, sums.has(to.join()), `${[a, b, c, d]} to ${to}`);
      if (r) assert.equal([r[0] * a + r[1] * c, r[0] * b + r[1] * d].join(), to.join());
      if (r) hits++;
    }
    assert.ok(hits > 0);
  }
});

test("modulo n: the inverse, the column of the proof, and the two counts", () => {
  for (const n of [2, 4, 6, 9, 12])
    for (const [a, b, c, d] of some(all(4, [-3, 0, 1, 2, 4]), 11) as number[][]) {
      const m = { a, b, c, d };
      const k = clock(m, n);
      assert.equal(k.zero.size * k.image.size, n * n);
      assert.equal(k.inverse !== undefined, k.zero.size === 1);
      assert.notEqual(k.inverse === undefined, k.kills === undefined);
      if (k.kills !== undefined) {
        const x = column(m, k.kills, n);
        assert.ok(x.some(Boolean));
        assert.ok(send(m, x).every((v) => mod(v, n) === 0));
      }
    }
});

test("the polynomial through points", () => {
  const p: P2[] = [[-3, -2], [-1, 2], [1, -1], [3, 2], [4, 4]];
  for (const n of upTo(6)) p.slice(0, n).forEach(([x, y]) => assert.ok(Math.abs(value(through(p.slice(0, n))!, x) - y) < 1e-9));
  assert.equal(through([[1, 1], [1, 2]]), null);
  assert.deepEqual(differences([[1, 0], [3, 0], [7, 0]]), [2, 6, 4]);
});

test("ways and tilings: the sums with and without signs, and the determinant that counts", () => {
  assert.equal(ways(upTo(5).map(() => upTo(5).map(() => true))).length, 120);
  let regions = 0;
  for (const seed of upTo(400)) {
    const on = new Set(upTo(24).filter((s) => (Math.imul(seed + 1, 2654435761 + s * 40503) >>> 13) % 7 > 1));
    const { whole, hole } = shape(on);
    const [t, k] = [tilings(on), kasteleyn(on)];
    if (k === null) assert.equal(t.length, 0);
    const terms = [0, 1, 2, 3].map((p) => t.filter((x) => termOf(on, x) === p).length);
    if (k !== null) assert.equal(k, Math.round(Math.hypot(terms[0] - terms[2], terms[1] - terms[3])));
    if (whole && !hole && k !== null) {
      regions++;
      assert.equal(k, t.length);
    }
    for (const x of t.slice(0, 5)) for (const d of x) {
      const o = twin(x, d);
      if (!o) continue;
      const f = flip(x, d, o);
      assert.ok(t.some((y) => y.join(";") === f.join(";")));
      assert.equal(termOf(on, f), termOf(on, x));
    }
  }
  assert.ok(regions > 5);
  const ring = new Set([0, 1, 2, W, W + 2, 2 * W, 2 * W + 1, 2 * W + 2]);
  assert.deepEqual([tilings(ring).length, kasteleyn(ring), shape(ring).hole], [2, 0, true]);
  assert.equal(tilings(new Set(upTo(24))).length, 281);
  assert.ok(black(0));
});
