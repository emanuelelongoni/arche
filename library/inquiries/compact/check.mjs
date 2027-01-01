// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 3;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const range = (n) => Array.from({ length: n }, (_, i) => i);

// the box of balls: every play ends; ten for one gives 1, 11, 111
for (let k = 0; k < 300; k++) {
  let s = { box: X.boxOf(1 + Math.floor(4 * rnd())), steps: 0 }, n = 0;
  while (X.full(s.box)) {
    const has = [1, 2, 3, 4].filter((m) => s.box[m]);
    s = X.take(s, has[Math.floor(rnd() * has.length)], Math.floor(5 * rnd()), rnd() < 0.5);
    assert(n++ < 1e5);
  }
}
for (const [m, n] of [[1, 1], [2, 11], [3, 111]]) {
  let s = { box: X.boxOf(m), steps: 0 };
  for (let i = m; i > 0; i--) s = X.take(s, i, 10, true);
  assert.equal(s.steps, n), assert.equal(X.full(s.box), 0);
}
assert.equal(X.ballWords({ box: X.boxOf(3), steps: 0 }), "0 steps so far. In the box is 1 ball.");
// the rule with k balls in step k: played, and by the formulas
{
  const play = (m) => {
    const box = [m];
    let step = 1;
    while (box.length) {
      const b = box.pop();
      for (let i = 0; b > 1 && i < step; i++) box.push(b - 1);
      step++;
    }
    return step - 1;
  };
  assert.deepEqual([1, 2, 3, 4].map(play), [1, 2, 4, 14]);
  const f3 = (k) => 2n ** k * (k + 2n) - 1n;
  assert.equal(f3(1n), 5n), assert.equal(f3(2n), 15n), assert.equal(f3(f3(3n)), 22539988369407n), assert.equal(f3(3n), 39n);
  for (let k = 1; k < 7; k++) {
    let x = k + 1;
    for (let i = 0; i < k; i++) x = 2 * x + 1;
    assert.equal(BigInt(x), f3(BigInt(k)));
  }
  assert(22539988369406 / (365.25 * 86400) > 700000);
  assert.equal(f3(4n), 95n), assert(f3(95n) > 10n ** 30n);
}

// the search tells the truth about all streams
for (const [name, q] of Object.entries(X.questions)) {
  let s = X.newSearch(), n = 0;
  const plays = new Set();
  while (!s.over) (s = X.askOnce(s, q.ask)), assert(++n < 5000), assert(!plays.has(JSON.stringify(s.told))), plays.add(JSON.stringify(s.told));
  const truth = range(4096).some((k) => q.ask((i) => (k >> (i - 1)) & 1));
  assert.equal(s.answer, truth, name);
  assert.equal(truth, ["hidden", "mirror"].includes(name));
  assert(s.told.every(([p]) => p <= 12));
  assert(!/undefined|NaN/.test(X.searchWords(s)));
}

// umbrellas: the cutting stops, the keepers cover their pieces; without the person at one third it does not stop
for (const [name, kind] of Object.entries(X.sizes)) for (let size = 0.2; size < 1.45; size += 0.05) {
  let list = X.wholeStreet(kind, size), n = 0;
  while (list.some((p) => !p.by) && n < 14) (list = X.cutAgain(list, kind, size)), n++;
  close(list.reduce((s, p) => s + p.v - p.u, 0), 1);
  for (const { u, v, by } of list) if (by) assert(by.x >= u && by.x <= v && by.x - by.r < u && by.x + by.r > v && Math.abs(by.r - size * kind.r(by.x)) < 1e-12);
  assert.equal(list.some((p) => !p.by), name === "none", `${name} ${size}`);
  if (name === "none") assert.equal(list.filter((p) => !p.by && p.u < 1 / 3 && p.v > 1 / 3).length, 1);
  if (name === "third") assert(list.some((p) => p.by.x === 1 / 3));
}

// the hinge
assert(range(101).every((i) => X.triangle(50 + i) <= X.triangle(90)));
assert(X.hingeWords(90).includes("has 100 %") && X.hingeWords(70).includes("has about 94.0 %"));
for (let deg = 50; deg <= 135; deg++) assert.equal(/has about (?!100)/.test(X.hingeWords(deg)), deg !== 90);
assert.equal(X.partWords(26), "about 37 %"), assert.equal(X.partWords(35), "50 %");

// squared paper: the same table, and then the distance is at most the diagonal
{
  const K = X.moved(X.egg, [0.47, 0.53], 1);
  let same = 0;
  for (let k = 0; k < 3000; k++) {
    const n = [4, 8, 16][k % 3], w = k % 2 ? 0.3 / n : 0.02, L = X.moved(X.egg, [0.47 + w * (rnd() - 0.5), 0.53 + w * (rnd() - 0.5)], 1 + w * (rnd() - 0.5));
    if (String(X.table(K, n)) !== String(X.table(L, n))) continue;
    same++;
    assert(X.distance(K, L) <= Math.SQRT2 / n);
  }
  assert(same > 100, String(same));
  close(X.distance(K, K), 0);
  for (const [d, said] of [[0, "is 0."], [1e-4, "is positive and less than 0.0005."], [X.distance(K, X.moved(X.egg, [0.4700000001, 0.53], 1)), "is positive and less than 0.0005."], [0.1234, "is about 0.123."]]) assert(X.cellWords([true], [true], 8, d).endsWith(said));
  close(X.distance(K, X.moved(X.egg, [0.57, 0.53], 1)), 0.1, 1e-3);
  assert(X.table(K, 4).filter(Boolean).length > 3);
}

// texts: the first two are calm as far as one looks, and the calm text of the third is a row of zeros
{
  const N = 20000;
  for (const name of ["morse", "gold"]) {
    const w = X.beginning(name, N);
    for (let length = 1; length < 10; length++) for (let start = 0; start < 61; start += 7) {
      const a = X.wait(X.places(w.slice(0, 1000), start, length)), b = X.wait(X.places(w, start, length));
      assert(a > 0 && a === b, `${name} ${start} ${length} ${a} ${b}`);
    }
  }
  assert.equal(X.beginning("morse", 8).join(""), "01101001"), assert.equal(X.beginning("gold", 8).join(""), "01001010"), assert.equal(X.beginning("rare", 14).join(""), "01001000100001");
  const rare = X.beginning("rare", N).join("");
  for (let m = 2; m < 100; m++) assert.equal(rare.split(`1${"0".repeat(m)}1`).length, 2);
  assert(X.wait(X.places(X.beginning("rare", 10000), 1, 1)) > X.wait(X.places(X.beginning("rare", 1000), 1, 1)));
}

// roads
for (let k = 0; k < 500; k++) {
  const a = 1.9 * rnd() - 1, b = a + (1 - a) * (0.05 + 0.95 * rnd()), n = 4000, h = (b - a) / n;
  let s = 0;
  for (let i = 0; i < n; i++) s += (a + (i + 0.5) * h) ** 2 * (2 / (b - a)) ** 2 * h;
  close(s, X.cost(a, b, false), 1e-5);
  assert(X.cost(a, b, true) >= 2 - 1e-12);
}
for (const e of [1, 0.3, 0.01]) close(X.cost(-e, e, false), (2 * e) / 3);
close(X.cost(-1, 1, true), 2);
assert(X.roadWords(-1, 1, true, 2).startsWith("This road costs exactly 2. "));
assert(X.roadWords(-1, 0.99999, true, X.cost(-1, 0.99999, true)).startsWith("This road costs a little above 2. Your cheapest so far: a little above 2."));
assert(X.roadWords(-0.8, 0.7, true, 2).startsWith("This road costs about 2.6667. Your cheapest so far: exactly 2."));

// the product, unavoidable words
for (let k = 0; k < 2000; k++) {
  const x = range(10).map(rnd), s = x.reduce((a, b) => a + b);
  assert(x.reduce((a, b) => a * b) <= (s / 10) ** 10 + 1e-15);
}
assert(range(32).every((k) => /11|00|0101/.test(k.toString(2).padStart(5, "0"))));
assert(!/11|00|0101/.test("1010"));

// the point q stays in the oval, whatever direction the line has
for (let turn = 0; turn < 360; turn += 3)
  for (let tilt = -85; tilt <= 85; tilt += 5) for (const eps of [6, 26, 50]) {
    const { k, p, d, q } = X.squeezed(turn, eps, tilt), s = eps / X.DISC;
    assert(X.insideOval(q) && X.insideOval(d));
    close(Math.hypot(q[0] - p[0], q[1] - p[1]), eps);
    q.forEach((c, i) => close(c, (1 - s) * k[i] + s * d[i]));
  }

// the first two texts: each stretch of 4 (or 3) blocks holds the block of 0
for (const [name, times] of [["morse", 4], ["gold", 3]]) {
  const T = X.beginning(name, 20000).join("");
  let A = "0";
  for (let n = 0; n < 8; n++, A = [...A].map((c) => (c === "0" ? "01" : name === "morse" ? "10" : "0")).join("")) {
    assert(T.startsWith(A));
    for (let at = 0; at + times * A.length < 5000; at++) assert(T.slice(at, at + times * A.length).includes(A));
  }
}

// no one distance for 1/x
for (let n = 1; n < 1000; n++) close(1 / (1 / (n + 1)) - 1 / (1 / n), 1, 1e-9);
