import assert from "node:assert/strict";
import test from "node:test";
import { allWords, apart, carried, division, endOf, exact, from, means, returns, rho, table, walk } from "../../components/study/hands/top-orbits/walk.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} ${b}`);

test("two times show the same point exactly if both are past the tail and differ by whole rounds", () => {
  for (const [m, k] of [[56, 10], [12, 10], [28, 2], [100, 2], [17, 3]]) {
    const { tail, cycle } = walk((r) => (r * k) % m, 1);
    const [t, p] = [tail.length, cycle.length];
    const at = [1];
    while (at.length < 3 * (t + p)) at.push((at[at.length - 1] * k) % m);
    for (let i = 0; i < at.length; i++) for (let j = i + 1; j < at.length; j++) assert.equal(at[i] === at[j], i >= t && (j - i) % p === 0);
    assert.equal(rho(t, p).length, t + p);
  }
});

test("the digits of a division are those of the fraction", () => {
  for (let m = 2; m <= 128; m++) {
    const { before, block } = division(1, m, 10);
    // before.block block … = (before block − before) / 10^t (10^p − 1), in whole numbers
    const whole = (d: number[]) => BigInt(d.join("") || "0");
    const [t, p] = [BigInt(before.length), BigInt(block.length)];
    const top = whole(before) * (10n ** p - 1n) + whole(block);
    assert.equal(top * BigInt(m), 10n ** t * (10n ** p - 1n), `1/${m}`);
  }
});

test("what the picture says about the end of an orbit", () => {
  assert.equal(endOf(1, 0.5).p, 2);
  assert.equal(endOf(0.5, 0.5).p, 1);
  assert.equal(endOf(1.3, 0.5).p, 4);
  assert.equal(endOf(1.76, 0.5).p, 3);
  assert.equal(endOf(2, 0.37).p, 0);
  // Where a cycle is about to double.
  assert.deepEqual(endOf(0.75, 0.5), { p: 1, at: [2 / 3] });
  const { p, at } = endOf(1.25, 0.5);
  assert.equal(p, 2);
  close(1 - 1.25 * at[0] ** 2, at[1]);
  close(1 - 1.25 * at[1] ** 2, at[0]);
});

test("the point on the cylinder, and what is kept and falls", () => {
  close(carried(4), 25 / 12);
  let uv: [number, number] = [1, 5];
  for (let i = 0; i < 6; i++) {
    const next = means(uv);
    close(next[0] * next[1], 5);
    assert.ok(Math.abs(next[0] - next[1]) <= Math.abs(uv[0] - uv[1]) / 2 + 1e-12);
    uv = next;
  }
  const x = [3, 1, 4, 1, 5, 9];
  for (const both of [true, false]) close(table(x, both).reduce((a, b) => a + b), 23);
});

test("the number with all words visits the interval of each word", () => {
  const s = allWords(8);
  assert.ok(s.startsWith("0100011011000001"));
  for (let m = 1; m <= 6; m++)
    for (let i = 0; i < 2 ** m; i++) {
      const w = i.toString(2).padStart(m, "0");
      const n = s.indexOf(w);
      assert.ok(n >= 0 && s.indexOf(w, n + 1) > n);
      const v = from(s, n);
      assert.ok(v >= i / 2 ** m && v <= (i + 1) / 2 ** m, `${w} ${v}`);
    }
});

test("one tenth and the number that a computer stores for it", () => {
  const q = 10n * 2n ** 55n;
  const [u, v] = [exact(2n ** 55n, q, 70), exact(36028797018963970n, q, 70)];
  let y = 0.1;
  v.forEach((k, n) => {
    close(Number((k * 10n ** 18n) / q) / 1e18, y, 1e-15);
    if (n >= 55) assert.equal(k, 0n);
    y = (2 * y) % 1;
  });
  close(apart(u[55], v[55], q), 0.2);
  for (let n = 0; n < 53; n++) close(apart(u[n + 1], v[n + 1], q), 2 * apart(u[n], v[n], q), 1e-15);
});

test("the times of return within one second", () => {
  assert.equal(returns(3 / 2, 1).length, 2);
  assert.equal(returns(5 / 3, 9).length, 3);
  assert.equal(returns(17 / 12, 40).length, 12);
  assert.equal(returns(Math.SQRT2, 1).length, 3);
  assert.equal(returns(Math.SQRT2, 60).length, 121);
});
