// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);
const row = (p, q, r) => Math.abs((q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])) < 1e-9;

// the sieve
for (let a = 1; a < 30; a++) for (let b = 1; b < 30; b++) near(X.height(a, b, 0), a * b), near(X.height(a, b, b), b * b), near(X.height(a, b, -a), a * a);
const hit = new Set(X.range(5, 2).flatMap((a) => X.range(19, 2).map((b) => a * b)));
for (let n = 2; n <= 40; n++) assert.equal(!hit.has(n), X.prime(n));

// the sheet for quadratic equations
for (let p = -7; p <= 7; p++) for (let q = -7; q <= 7; q++) for (const x of X.solutions(p, q)) near(x * x + p * x + q, 0), assert(row([0, p], [1, q], X.onCurve(x)));
for (const [u, v] of [[1, 1], [2, 3], [0.4, 7]]) { const r = Math.sqrt(3) / 2, w = (u * v) / (u + v); assert(row([u, 0], [-v / 2, v * r], [w / 2, w * r])); }
for (const [w, h] of [[70, 1.8], [3, 2]]) { const b = w / h ** 2; near((1 - (h * h) / (1 + h * h)) * w - ((h * h) / (1 + h * h)) * b, 0); }

// people: who is highest against the horizon is the tallest
for (const s of X.scenes) {
  const r = s.map((p) => { const v = X.seen(p); return (v.foot - v.top) / v.foot; });
  r.forEach((v, i) => near(v * X.EYE, s[i][2]));
  assert.equal(r.indexOf(Math.max(...r)), X.tallest(s));
}

// the constructions, also with the horizon near
const meet = (p, q, r, s) => { const h = (v) => [...v, 1], m = X.cross(X.cross(h(p), h(q)), X.cross(h(r), h(s))); return [m[0] / m[2], m[1] / m[2]]; };
for (const k of [0.1, 0.3, 0.42]) for (const a of [0.5, 2, 3]) for (const b of [0.75, 1.5, 2.25]) {
  const f = X.bring(k), s = X.construct.sum(a, b), m = X.construct.product(a, b), same = (x, y) => (near(x[0], y[0], 1e-6), near(x[1], y[1], 1e-6));
  near(meet(f([a, 0]), f(s.U), f(s.end), f(s.V))[1], 1 / k, 1e-6);
  near(meet(f([1, 0]), f(m.U), f([b, 0]), f(m.R))[1], 1 / k, 1e-6);
  near(meet(f([a, 0]), f(m.U), f(m.end), f(m.R))[1], 1 / k, 1e-6);
  same(f([a + b, 0]), [a + b, 0]);
}

// the nine points: both parallels only for the golden number
near(X.figure((1 + Math.sqrt(5)) / 2).angle, 0);
assert(X.figure(1.617).angle > 0 && X.figure(1.619).angle < 0);

// triangles: each line has at least three, the sheet has at least n - 2 and at most n(n-2)/3
for (const n of [4, 5, 6, 7]) {
  const L = X.drawing(n), on = X.fields(X.sent(L, -1)).triangles.length, all = X.range(n).map((k) => X.fields(X.sent(L, k)));
  assert(on >= n - 2 && on <= (n * (n - 2)) / 3, `${n} lines, ${on}`);
  const total = all.map((f) => f.triangles.length + f.angles.length);
  assert(all.every((f) => f.angles.length >= 3));
  assert.equal(new Set(total).size, 1);
  assert.equal(all.reduce((s, f) => s + f.angles.length, 0), 3 * total[0]);
  assert(total[0] >= n && total[0] >= on);
}

// six special lines: ten triangles, five at each line, whichever is sent away
for (const k of X.range(6)) { const f = X.fields(X.sent(X.drawing(X.SPECIAL), k)); assert.equal(f.angles.length, 5); assert.equal(f.triangles.length, 5); }

// each point of the figure of nine lies on at least three of the lines
const nine = ["v2 w3 w4", "v1 w1 c", "v3 w1 w2", "v4 w4 c", "v2 v4 w1", "v3 w3 c", "v1 v3 w4", "v2 w2 c", "v1 v4 w2 w3"].map((l) => l.split(" "));
for (const p of new Set(nine.flat())) assert(nine.filter((l) => l.includes(p)).length >= 3);

// order on the ring
const turn = ([a, b, c]) => Math.sign((a - b) * (b - c) * (c - a));
for (const c of [-3, 0.5, 1.5, 2.5, 7]) assert.equal(turn([0, 1, 2].map((x) => 1 / (x - c))) , -turn([0, 1, 2]));
for (const [a, b] of [[1, 2], [-3, 5], [2, 7]]) assert(row([a, a ** 3], [b, b ** 3], [-a - b, (-a - b) ** 3]));
