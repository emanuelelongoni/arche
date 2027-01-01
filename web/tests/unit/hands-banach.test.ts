import assert from "node:assert/strict";
import { test } from "node:test";
import { LAMPS, against, arrive, diagonal, drive, entry, honest, left, piled, sums, trades, white, windows } from "../../components/study/hands/ana-banach/near.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("the honest prices are those at which no basket earns", () => {
  const [low, high] = honest(2);
  close(low, 3), close(high, 3.75);
  for (let a = 0; a <= 4; a += 0.25)
    for (let p = 0; p <= 7; p += 0.05) {
      const nobody = trades(a, p).every((t) => t.unpack <= 1e-9 && t.pack <= 1e-9);
      const [l, h] = honest(a);
      assert.equal(nobody, p >= l - 1e-9 && p <= h + 1e-9);
    }
});

test("the cart arrives after the correction, and never with less than four newton", () => {
  close(drive([4, 4, 4, 4, 4, -4, -4, -4, -4, -4])[10].x, 1);
  let seed = 7;
  const next = () => ((seed = (seed * 16807) % 2147483647) / 2147483647) * 18 - 9;
  for (let k = 0; k < 200; k++) {
    const plan = arrive(Array.from({ length: 10 }, next));
    const end = drive(plan)[10];
    close(end.x, 1, 1e-9), close(end.v, 0, 1e-9);
    assert.ok(Math.max(...plan.map(Math.abs)) >= 4 - 1e-9);
  }
});

test("windows on the lamps", () => {
  const see = (i: number, n: number, own = [1, 1, 0, 1, 0, 0, 0, 0]) => windows((m) => LAMPS[i][1](m, own), n, 4096);
  assert.deepEqual(see(0, 8), { low: 0.5, high: 0.5 });
  assert.deepEqual(see(1, 64), { low: 0, high: 1 });
  assert.deepEqual(see(2, 16), { low: 3 / 8, high: 3 / 8 });
  // Off for 1 second, on for 2, off for 4.
  assert.deepEqual(Array.from({ length: 8 }, (_, n) => LAMPS[1][1](n, [])), [0, 1, 1, 0, 0, 0, 0, 1]);
});

test("every choice of weights has a good list that gives -1", () => {
  assert.equal(against([0, 0, 0]), null);
  for (const f of [[1, 2, 4], [0, -3, 5], [0, 0, 7], [2, -1, 0]]) {
    const a = against(f)!;
    close(a.entry * f[a.k] + (f[a.k + 1] ?? 0), -1);
  }
});

test("the stripes, seen by an instrument and on the average", () => {
  for (let n = 1; n < 10; n++) {
    let count = 0;
    for (let i = 0; i < 100000; i++) count += Math.floor((0.3 + (0.5 * (i + 0.5)) / 100000) * 2 ** n) % 2;
    close(white(n, 0.3, 0.8), count / 100000, 1e-3);
    assert.ok(Math.abs(white(n, 0.3, 0.8) - 0.5) <= 2 ** -n / 0.5 + 1e-12);
    const p = piled(n);
    close(Math.sqrt(p.reduce((s, v) => s + (v - 0.5) ** 2, 0) / p.length), 1 / (2 * Math.sqrt(n)));
  }
});

test("from its kth member on the diagonal list agrees in the kth column", () => {
  for (let c = 0; c < 32; c++) {
    const keep = [0, 1, 2, 3, 4].map((k) => (c >> k) & 1);
    const d = diagonal(keep, 5);
    assert.ok(d[4] < 64);
    d.forEach((r, i) => {
      assert.ok(i === 0 || r > d[i - 1]);
      assert.ok(left(r, keep, i + 1));
      for (let k = 0; k <= i; k++) assert.equal(entry(r, k), keep[k]);
    });
  }
});

test("rough answers add up to a third exactly if the factor lies between 0 and 2/3", () => {
  for (let c = 1; c <= 80; c++) {
    const near = Math.abs(sums(c / 100, 3000)[3000] - 1 / 3) < 1e-6;
    assert.equal(near, c < 200 / 3);
  }
});
