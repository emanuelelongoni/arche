import assert from "node:assert/strict";
import { test } from "node:test";
import { LAMPS, MOST, against, arrive, beyond, diagonal, drive, entry, honest, left, near, piled, put, sums, trades, white, whole, windows } from "../../components/study/hands/ana-banach/near.ts";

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

test("the cart arrives exactly after the correction, and never with less than four newton", () => {
  const text = whole([4, 4, 4, 4, 4, -4, -4, -4, -4, -4]);
  assert.ok(drive(text).there);
  assert.deepEqual(arrive(text), text);
  let seed = 7;
  const next = () => ((seed = (seed * 16807) % 2147483647) % 37) - 18;
  for (let k = 0; k < 200; k++) {
    let start = whole(Array(10).fill(0));
    for (let i = 0; i < 10; i++) start = put(start, i, next());
    const plan = arrive(start);
    assert.ok(drive(plan).there);
    assert.ok(plan.n.some((w) => (w < 0n ? -w : w) >= 4n * plan.d));
    // the forces as ordinary numbers, one tenth of a second after the other
    let [x, v] = [0, 0];
    for (const w of plan.n) (x += v / 10 + near(w, plan.d) / 200), (v += near(w, plan.d) / 10);
    close(x, 1), close(v, 0);
  }
});

test("a plan very near to that of the text is not taken for it", () => {
  const four = (i: number) => (i < 5 ? 8 : -8);
  let plan = put(whole([4, 4, 4, 4, 4, -4, -4, -4, -4, -4]), 1, 9);
  for (const keep of [7, 1, 7, 1]) {
    plan = arrive(plan);
    for (let i = 0; i < 10; i++) if (i !== keep) plan = put(plan, i, four(i));
  }
  assert.ok(Math.abs(near(plan.n[1], plan.d) - 4) < 1e-9);
  assert.ok(!drive(plan).there);
  assert.ok(drive(arrive(plan)).there);
});

test("the plan stops growing before the picture's numbers fail", () => {
  let plan = whole([9, -9, -9, -9, -9, -9, -9, 9, 9, 9]);
  let presses = 0;
  for (; presses < 200 && !beyond(arrive(plan)); presses++) {
    plan = arrive(plan);
    const top = Math.max(9, ...plan.n.map((w) => Math.abs(near(w, plan.d))));
    assert.ok(top <= MOST);
    const half = Math.floor(2 * top);
    for (let i = 1; i < 10; i++) {
      plan = put(plan, i, i < 7 ? -half : half);
      assert.equal(near(plan.n[i], plan.d), (i < 7 ? -half : half) / 2);
    }
  }
  assert.ok(presses > 0 && presses < 200);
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
