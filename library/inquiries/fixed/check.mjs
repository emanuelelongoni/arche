// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const words = (w) => (assert(typeof w === "string" && !/NaN|undefined|null|Infinity/.test(w), w), assert.equal((w.match(/\$/g) ?? []).length % 2, 0, w), w);
const { PHI } = X, range = (n) => Array.from({ length: n }, (_, i) => i);

// the strip
assert.equal(X.rowOf(1, 3), "RL"), assert.equal(X.rowOf(1, 5), "RRLL");
for (let n = 3; n < 60; n += 2) for (let p = 1; p < n; p++) {
  let x = rnd();
  const e = x - p / n, row = X.rowOf(p, n);
  for (const s of row) x = X.fold(x, s);
  close(x - p / n, e / 2 ** row.length, 1e-12);
}
{
  let x = 0.5;
  const way = [x];
  for (const s of "RLRL") way.push((x = X.fold(x, s))), words(X.stripWords(way, 1, 3));
  assert.deepEqual(way, [0.5, 0.75, 0.375, 0.6875, 0.34375]);
  // "about" unless the five decimals are exact, also where the numbers of the computer cannot tell
  const after = (x0, row) => [...row].reduce((w, s) => [...w, X.fold(w.at(-1), s)], [x0]);
  assert.match(words(X.stripWords(after(0.5, "RLRL"), 1, 3)), /at \$0\.34375\$/);
  assert.match(words(X.stripWords(after(0.33, "RLRLRRLLRLLLLLRLLLRLRLRRRLRRRRRLLLLLLLLR"), 1, 3)), /at about \$0\.50192\$/);
  assert.match(words(X.stripWords(after(0.2, X.rowOf(1, 5)), 1, 5)), /exactly at/);
  for (let m = 1; m < 100; m++) assert.match(words(X.stripWords([m / 100], 1, 3)), /mark is at \$/);
}

// one and one over
for (const x of [1, 100, 0.01, -0.62, -3]) {
  const all = X.ladder(x, 40);
  close(all.at(-1).x, PHI), close(all.at(-1).factor, -1 / PHI ** 2, 1e-9);
  for (let i = 1; i < 12; i++) close(all[i].x - PHI, all[i].factor * (all[i - 1].x - PHI), 1e-6);
}
assert.equal(X.ladder(-0.5, 9).at(-1).x, 0);
{
  const F = [0, 1, 1];
  while (F.length < 30) F.push(F.at(-1) + F.at(-2));
  for (let m = 1; m < 29; m++) close(F[m], (PHI ** m - (-1 / PHI) ** m) / Math.sqrt(5)), close(F[m + 1] + F[m] / PHI, PHI ** m);
  for (const u of [-1, -1 / 2, -2 / 3, -3 / 5]) { let x = u, k = 0; while (Math.abs(x) > 1e-9 && k++ < 9) x = X.step(x); assert(Math.abs(x) < 1e-9); }
  for (let i = 0; i < 99; i++) { const x = 9 * rnd() - 4, u = (y) => (y - PHI) / (y + 1 / PHI); close(u(X.step(x)), -u(x) / PHI ** 2, 1e-6); }
}
close(0.38197, 1 / PHI ** 2, 1e-4), assert(((1 / (2 * PHI)) / PHI ** -2) ** 100 < 1e-9 && ((1 / (2 * PHI)) / PHI ** -2) ** 100 > 1e-10);

// the mill: the new names do what the text says, and the numbers come back after 3, 4, 5, 6 steps
const turned = (a, b) => ((((a - b) % (2 * Math.PI)) + 3 * Math.PI) % (2 * Math.PI)) - Math.PI;
for (const [a, n] of [[1, 3], [Math.SQRT2, 4], [PHI, 5], [Math.sqrt(3), 6]]) for (let i = 0; i < 50; i++) {
  const x = 6 * rnd() - 3;
  let y = x;
  for (let k = 1; k <= n; k++) (y = X.mill(a, y)), assert.equal(Math.abs(X.angle(y) - X.angle(x)) < 1e-6, k === n);
}
for (let i = 0; i < 300; i++) {
  const x = 8 * rnd() - 4, a = -0.9 + 2.8 * rnd(), b = 2 + 1e-6 + rnd(), p = (b + Math.sqrt(b * b - 4)) / 2;
  assert(Math.abs(turned(X.name(a, X.mill(a, x)), X.name(a, x) + 2 * Math.acos(a / 2))) < 1e-6);
  if (Math.abs(x - 1) > 1e-3 && Math.abs(x) > 1e-3) close(X.name(2, X.mill(2, x)), X.name(2, x) + 1, 1e-6);
  if (Math.abs(x - 1 / p) > 1e-2 && Math.abs(x) > 1e-2 && p > 1.1) close(X.name(b, X.mill(b, x)), X.name(b, x) / p ** 2, 1e-6);
  words(X.millWords(a, [x, X.mill(a, x)])), words(X.millWords(b, [x])), words(X.millWords(2, [0, Infinity]));
}
assert.match(X.millWords(1, [2, 0.5, -1, 2]), /After 3 steps the walk was back/);
{ // near the edges of what is shown: no false 0, 1 or ∞
  let y = 2;
  for (let k = 0; k < 17; k++) y = X.mill(-0.3, y);
  assert.match(words(X.millWords(-0.3, [2, y])), /a positive number less than/);
  assert.match(X.millWords(1, [2, 1e10]), /a positive number more than/), assert.match(X.millWords(1, [1, 0]), /: \$0\.000\$/);
  assert.match(words(X.stripWords([0.5, 2 ** -18], 1, 3)), /not on it/), assert.match(words(X.stripWords([0.5, 1 - 2 ** -18], 1, 3)), /right edge/);
  assert.match(words(X.gameWords([[0.0002, 0.0002, 0.9996]], false)), /scissors more than/);
}

// the field: split, factors, the form, four friends
for (let i = 0; i < 100; i++) {
  let P = range(5).map(() => [rnd(), rnd()]);
  const m = X.middle(P), { A, B } = X.split(P), Q = X.walk(P), s = X.split(Q);
  P.forEach((p, k) => [0, 1].forEach((c) => {
    close(A[k][c] + B[k][c] + m[c], p[c]);
    close(A[(k + 4) % 5][c] + A[(k + 1) % 5][c], A[k][c] / PHI, 1e-9), close(B[(k + 4) % 5][c] + B[(k + 1) % 5][c], -B[k][c] * PHI, 1e-9);
    // after five signals A is −(φ/2)^5 times itself and B is (1/(2φ))^5 times itself, so after ten both factors are positive
  }));
  close(X.middle(Q)[0], m[0]);
  let U = P;
  for (let k = 0; k < 10; k++) U = X.walk(U);
  const t = X.split(U);
  range(5).forEach((k) => [0, 1].forEach((c) => (close(t.A[k][c], A[k][c] * (PHI / 2) ** 10, 1e-9), close(t.B[k][c], B[k][c] * (1 / (2 * PHI)) ** 10, 1e-9))));
  words(X.fieldWords(P, P, 0)), words(X.fieldWords(P, Q, 1)), words(X.partWords(P, 0)), words(X.partWords(Q, 1)), words(X.partWords(P.map(() => [1, 1]), 2));
  // two signals are half of the next friend and a quarter of that friend's neighbours, and in the end the outline turns upside down
  const R = X.walk(Q);
  [0, 1].forEach((c) => close(R[0][c], (P[0][c] + 2 * P[1][c] + P[2][c]) / 4));
  const mid = X.middle(P), V = X.walk(U).map((p, k) => [0, 1].map((c) => mid[c] - (p[c] - mid[c]) * (2 / PHI))), end = X.split(U).A;
  if (X.size(end) > 1e-3) range(5).forEach((k) => assert(Math.hypot(V[k][0] - U[(k + 3) % 5][0], V[k][1] - U[(k + 3) % 5][1]) < 1e-3));
  const four = X.walk(range(4).map(() => [rnd(), rnd()]));
  [0, 1].forEach((c) => close(four[0][c] + four[2][c], four[1][c] + four[3][c]));
}
close(Math.cos(Math.PI / 5), PHI / 2), close(Math.cos((2 * Math.PI) / 5), 1 / (2 * PHI));

// the machine
for (const d of [8, 16, 30]) {
  const all = X.rows(d, 61), hundred = ([a]) => a[0] === 100n && a[1] === 1n, stays = { 8: 20, 16: 32, 30: 56 }[d];
  assert.equal(all.findIndex((r, i) => i && hundred(r) && hundred(all[i - 1])), stays), assert(all.slice(stays).every(hundred));
  all.forEach(([, [a, b]], n) => {
    const w = (k) => 4n * 5n ** BigInt(k) - 3n * 6n ** BigInt(k);
    assert.equal(a * w(n), b * w(n + 1));
  });
  for (let n = 1; n < 60; n++) { const [a, b] = all[n][1], [c, e] = all[n + 1][1]; assert.equal(c * a, e * (11n * a - 30n * b)); }
  assert(Math.abs(Number(X.decimal(all[60][1], 9)) - 6) < 0.001);
  for (let n = 3; n <= 61; n++) assert.equal(/stays there/.test(words(X.machineWords(all.slice(0, n), d))), n > stays);
}
assert.equal(X.decimal(X.round([-2n, 3n], 4), 6), "−0.666700"), assert.equal(X.decimal(X.round([99999n, 1n], 3), 1), "100000.0");
for (const u of [5, 6, 100]) close(111 - 1130 / u + 3000 / u / u, u);

// the game
for (let i = 0; i < 300; i++) {
  const q = [rnd(), rnd(), rnd()], s = q[0] + q[1] + q[2], p = q.map((v) => v / s), h = 0.05 + 0.9 * rnd();
  assert(X.product(X.year(p, 1, h)) < X.product(p));
  words(X.gameWords([p, X.year(p, 2, h)], true)), words(X.gameWords([p, X.year(p, 1, h)], false));
}
for (const w of [1, 1.5, 2, 3]) for (const h of [0.1, 0.4, 0.5, 0.6, 0.9]) {
  const d = [1e-5, 3e-6, -1.3e-5], p = X.year(d.map((v) => v + 1 / 3), w, h).map((v) => v - 1 / 3), S = (v) => v[0] ** 2 + v[1] ** 2 + v[2] ** 2;
  close(S(p) / S(d), X.near(w, h), 1e-3);
}
close(X.near(2, 0.5), 1, 1e-12), assert(X.near(2, 0.49) < 1 && X.near(2, 0.51) > 1 && X.near(1, 0.1) > 1);
{
  const end = (w, h) => { let p = [0.4, 0.33, 0.27]; for (let i = 0; i < 4000; i++) p = X.year(p, w, h); return Math.min(...p); };
  assert(end(1, 0.4) < 1e-6 && end(2, 0.4) > 0.333 && end(2, 0.6) < 0.32);
}

// the disc
for (const k of Object.keys(X.angles)) for (let r = 2; r <= 45; r++) {
  const s = X.spin(X.angles[k], r / 100);
  const told = words(X.discWords(s)), d = s.way.map(([x, y]) => Math.hypot(x, y));
  if (!s.gone) { const [, a, b] = told.match(/between \$([\d.]+)\$ and \$([\d.]+)\$/).map(Number); assert(a <= Math.min(...d) && b >= Math.max(...d) && b - a < Math.max(...d) - Math.min(...d) + 0.0021); }
  if (k === "golden" && r <= 30) assert(!s.gone && Math.min(...s.way.map(([x, y]) => Math.hypot(x, y))) > 0.6 * (r / 100));
}
for (let q = 1; q < 2000; q++) { const e = Math.abs(q * PHI - Math.round(q * PHI)); assert(e >= 1 / (4 * q)); }
for (const K of [1, 1000]) { const f = (x) => x / 2 + K * x * x, end = (x) => { for (let i = 0; i < 300 && x < 9; i++) x = f(x); return x; }; assert(end(0.99 / (2 * K)) < 1e-9 && end(1.01 / (2 * K)) > 1); }

// alone
{
  let x = 1, y = 1;
  for (let i = 0; i < 17; i++) x = Math.sqrt(Math.sqrt(5 * x));
  for (let i = 0; i < 9; i++) y = Math.sqrt(Math.sqrt(Math.sqrt(Math.sqrt(125 * y))));
  assert.equal(x.toFixed(10), "1.7099759466"), (x = Math.sqrt(Math.sqrt(5 * x)));
  assert.equal(x.toFixed(10), "1.7099759467"), assert.equal(Math.cbrt(5).toFixed(10), "1.7099759467");
  assert.equal(y.toFixed(10), "1.3797296615"), assert.equal((5 ** 0.2).toFixed(10), "1.3797296615");
  const angle = (P, k) => { const v = [1, 2].map((j) => [0, 1].map((c) => P[(k + j) % 3][c] - P[k][c])); return Math.acos((v[0][0] * v[1][0] + v[0][1] * v[1][1]) / Math.hypot(...v[0]) / Math.hypot(...v[1])); };
  const T = [[0, 0], [5, 0], [1, 3]], len = (i, j) => Math.hypot(T[i][0] - T[j][0], T[i][1] - T[j][1]), half = (len(0, 1) + len(1, 2) + len(2, 0)) / 2;
  const touch = range(3).map((k) => { const [i, j] = [(k + 1) % 3, (k + 2) % 3], t = (half - len(k, j)) / len(i, j); return [0, 1].map((c) => T[i][c] + t * (T[j][c] - T[i][c])); });
  range(3).forEach((k) => close(angle(touch, k), Math.PI / 2 - angle(T, k) / 2));
  let I = 0;
  for (let n = 30; n > 20; n--) I = (1 - I) / n;
  close(I, 0.0455448840758, 1e-11);
  let sum = 0;
  for (let i = 0; i < 20000; i++) { const t = (i + 0.5) / 20000; sum += (t ** 20 * Math.exp(t - 1)) / 20000; }
  close(I, sum, 1e-6);
  let [a, b] = [9, 2], first = 2;
  for (let i = 0; i < 4; i++) { const d = a - b; [a, b] = [(a + b) / 2, Math.sqrt(a * b)]; assert(a - b <= (d * d) / (8 * first) + 1e-15 && a - b <= d / 2 + 1e-15); }
}
