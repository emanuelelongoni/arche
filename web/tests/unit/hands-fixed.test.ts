import assert from "node:assert/strict";
import test from "node:test";
import { SLOW, decided, face, factor, flow, names, orbit, rest, run, saddle, stretched, toGate } from "../../components/study/hands/top-fixed/near.ts";

const close = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} ${b}`);

test("the fixed points of the cosine and of its double", () => {
  close(rest(1).p, 0.7390851332151607);
  close(rest(1).slope, -0.6736120291832148);
  close(rest(2).p, 1.0298665293222589);
  close(rest(2).slope, -1.714460536665025);
  // The slope is −1 for a factor between 1.31 and 1.32.
  assert.ok(rest(1.31).slope > -1 && rest(1.32).slope < -1);
});

test("in the ruler each step adds nearly q·c", () => {
  for (const { step, q, c } of SLOW) {
    const u = orbit(step, 0.5, 20000).map((x) => x ** -q);
    close(u[20000] - u[19999], q * c, 0.001);
    for (const s of [0.05, 0.3, 0.95]) assert.ok(orbit(step, s, 200).every((x, i, o) => x > 0 && (i === 0 || x < o[i - 1])));
  }
});

test("every runner comes home, and the near ones go far", () => {
  for (const s of [0.0001, 0.01, 0.3, 0.99]) assert.ok(toGate(orbit(run, s, 80)[80]) < 1e-6);
  for (const s of [0.0001, 0.001, 0.01]) assert.ok(Math.max(...orbit(run, s, 80).map(toGate)) > 0.4);
  assert.ok(Math.max(...orbit(run, 0.99, 80).map(toGate)) < 0.0100001);
});

test("the factor of the ruler is reached and not passed", () => {
  for (const [k, w] of [[3, 12], [2, 4], [4, 1]]) {
    const len = (x: number, y: number) => Math.max(Math.abs(x), w * Math.abs(y));
    let most = 0;
    for (let i = -10; i <= 10; i++) for (let j = -10; j <= 10; j++) if (i || j) most = Math.max(most, len(i / 20 + (k * j) / 10 / w, j / 20 / w) / len(i / 10, j / 10 / w));
    close(most, Math.max(0.5, factor(k, w)));
  }
});

test("the four faces agree with the motions", () => {
  assert.equal(face(-0.5, 1), "focus in");
  assert.equal(face(-0.5, -1), "saddle");
  assert.equal(face(3, 1), "node out");
  assert.equal(face(-2, 1), "node in");
  assert.equal(face(0, 1), "centre");
  const end = (T: number, D: number) => Math.hypot(...(flow([1, 0], T, D, 0.01, 1500, 1e9).at(-1) as [number, number]));
  assert.ok(end(-0.5, 1) < 0.05 && end(-3, 1) < 0.01 && end(0.5, 1) > 20 && end(-0.5, -1) > 20);
  close(end(0, 1), 1, 1e-6);
});

test("the dictionary translates the step into halving", () => {
  const all: [(x: number) => number, (x: number) => number][] = [[Math.sin, Math.asin], [(x) => x / 3, (x) => 3 * x], [(x) => x / (1 + x), (x) => x / (1 - x)]];
  for (const [f, back] of all)
    for (const v of [0.55, 0.75, 0.95]) {
      const h = names(f, back, v);
      close(h(1), 1);
      close(h((1 + f(1)) / 2), v);
      let last = 0;
      for (let x = 0.12; x < 1; x += 0.0137) {
        close(h(f(x)), h(x) / 2, 1e-8);
        assert.ok(h(x) > last);
        last = h(x);
      }
    }
});

test("above −4/7 one is thrown up, below down, and the later the nearer", () => {
  assert.equal(decided(-0.5)!.up, true);
  assert.equal(decided(-0.6)!.up, false);
  let n = 0;
  for (let e = 0.1; e > 1e-8; e /= 4) {
    const [u, d] = [decided(-4 / 7 + e)!, decided(-4 / 7 - e)!];
    assert.ok(u.up && !d.up && u.n >= n);
    n = u.n;
  }
  // What is decided stays decided.
  for (const y of [-0.9, -0.6, -0.55, -0.1]) {
    const end = orbit(saddle, [1, y], 60)[60][1];
    assert.equal(end > 0, decided(y)!.up);
  }
});

test("the stretched distance tends to the square of the angle", () => {
  close(stretched(0, 0), 2);
  close(stretched(0, 1), 2.3431457505, 1e-9);
  for (const t of [-1, -0.4, 0, 0.7, 1]) close(stretched(t, 14), Math.acos(t) ** 2, 1e-6);
});
