// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);

// looks: each is right, and the verdicts are
for (const x of X.hidden) for (let n = 1; n <= 9; n++) {
  assert(Math.abs(X.look(x, n) - x) < 10 ** -n);
  const [lo, hi] = X.known(x, n);
  assert(lo < x && x < hi);
}
const when = (c, x) => Array.from({ length: 9 }, (_, i) => X.verdict(c, X.known(x, i + 1))).findIndex((v) => v === "yes") + 1;
assert(when("not", 0.00037) >= 3);
assert(when("not", 2.5) === 1);
assert.equal(when("not", 0), 0);
assert.equal(when("is", 0), 0);
assert(when("whole", 2.5) > 0 && when("whole", 0) === 0);
assert(Array.from({ length: 9 }, (_, i) => X.verdict("is", X.known(0, i + 1))).every((v) => v === "open"));

// the ball: growth by e near the top, later down the nearer the start
near(X.place(1e-6, 1) / 1e-6, Math.E, 1e-6);
for (const x of [1e-10, 1e-5, 0.1]) near(X.place(x, X.downAfter(x)), X.VALLEY, 1e-9);
near(X.downAfter(1e-7) - X.downAfter(1e-6), Math.LN10, 1e-4);
assert.equal(X.place(0, 1e3), 0);
near(Math.log(1e6), 13.8155, 1e-3);
near(Math.log(1e12), 27.631, 1e-3);

// low or high after two looks
for (let i = 0; i <= 1000; i++) for (const e of [-0.00999, 0, 0.00999]) {
  const x = i / 1000;
  assert(x + e < 0.5 ? x < 0.52 : x > 0.48);
}

// the boxes
assert.deepEqual([1, 2, 3, 4, 5, 6, 7].map(X.steps), [0, 1, 7, 2, 5, 8, 16]);
assert.equal(X.boxes.A(3)[0], 7);
assert.equal(X.boxes.C(3)[0], 7);
const last = (b, s) => X.states(b, s).map(([, v]) => v);
assert.deepEqual(last("A", 40), ["confirmed", "confirmed", "open", "open"]);
assert.deepEqual(last("B", 60), ["open", "confirmed", "refuted", "open"]);
assert.deepEqual(last("C", 60), ["confirmed", "confirmed", "refuted", "open"]);
assert.deepEqual(last("D", 99), ["open", "open", "open", "open"]);

// the strange distance of whole numbers
const far = (a, b) => {
  if (a === b) return 0;
  let n = 1, f = 1;
  while ((a - b) % (f * (n + 1)) === 0) f *= ++n;
  return 1 / n;
};
for (let a = -30; a <= 30; a += 3) for (let b = -30; b <= 30; b++) for (let c = -30; c <= 30; c += 2) assert(far(a, c) <= Math.max(far(a, b), far(b, c)));

// partners: each point has an address, no two the same, and it leads back; all short addresses occur
for (const dim of [1, 2]) {
  const pts = X.list(dim, 120), words = pts.map((p) => X.address(dim, p));
  assert(words.every(Boolean));
  assert.equal(new Set(words.map(String)).size, pts.length);
  words.forEach((w, i) => {
    assert(w.length <= i);
    assert.deepEqual(X.at(dim, w).point, pts[i]);
  });
}
for (let a = 1; a <= 8; a++) for (let b = 1; b <= 8; b++) for (const dim of [1, 2]) assert.deepEqual(X.address(dim, X.at(dim, [a, b]).point), [a, b]);
assert.deepEqual(X.at(1, []).point, [0, 1]);

// the provinces of a head do not overlap and fill the box but for a small rest
for (const dim of [1, 2]) {
  const box = X.whole(dim), v = Array(dim).fill(0), size = (b) => b.reduce((s, [lo, hi]) => s * (hi - lo), 1);
  let sum = 0;
  for (let n = 1; n <= 40; n++) sum += size(X.province(box, v, n));
  assert(size(box) - sum > 0 && size(box) - sum < 1e-2);
}

// the new ruler
near(X.ruler(1 / 64, 1 / 128, 1), 64 + 1 / 128);

// verdicts on the whole line: at 10^n no stretch is long enough
for (let n = 1; n < 8; n++) assert(1 / (1 + (10 ** n - 1)) <= 10 ** -n * (1 + 1e-9) && 10 ** -n < 2 * 10 ** -n);

// continuous from below: rounding up may be passed on, rounding down may not
for (const b of [0.5, 1, 2.3]) {
  const up = (x) => Math.ceil(x) > b, down = (x) => Math.floor(x) > b;
  const e = 1e-9, first = (f) => { for (let x = -5; x <= 5; x += 0.25) if (f(x)) return x; };
  assert(up(first(up) - 0.25 + e));
  assert(!down(first(down) - e));
}
