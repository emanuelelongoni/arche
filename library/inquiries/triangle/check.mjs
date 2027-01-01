// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-7) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const same = (s, t, e = 1e-7) => s.forEach((x, i) => near(x, t[i], e));
let seed = 11;
const rnd = (a = 0, b = 1) => a + ((b - a) * (seed = (seed * 48271) % 2147483647)) / 2147483647;
const shape = () => { const u = [rnd(), rnd()].sort((a, b) => a - b); return [180 * u[0], 180 * (u[1] - u[0]), 180 * (1 - u[1])]; };
const pt = () => [rnd(-1, 1), rnd(-1, 1)], perms = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]];
const words = (n) => (n ? words(n - 1).flatMap((w) => [..."OABC"].map((l) => w + l)) : [""]);

for (let i = 0; i < 400; i++) {
  const s = shape();
  if (Math.min(...s) < 1 || s.some((x) => Math.abs(x - 90) < 0.5)) continue;
  // the map, and the triangle in the circle
  same(X.angles(X.place(s)), s);
  same(X.shapeOf(X.inCircle(s)), s, 1e-6);
  // the middles of the arcs: the angles, and where the corner A comes to rest
  const t0 = [0, 2 * s[2] * X.RAD, 2 * (s[2] + s[0]) * X.RAD], m = X.middles(t0);
  same(X.shapeOf(m.map(X.dir)), X.arcs(s), 1e-6);
  let t = t0;
  for (let k = 0; k < 60; k++) t = X.middles(t);
  const rest = X.dir(((2 / 3) * (s[2] - s[1])) * X.RAD);
  X.dir(t[0]).forEach((x, k) => near(x, rest[k], 1e-6));
  // the feet: angles, four ways back, first letter
  const tri = X.inCircle(s), f = X.feetOf(tri);
  same(X.shapeOf(f), X.feet(s), 1e-5);
  for (const l of "OABC") { const b = X.back(l, s); assert.equal(X.letter(b), l); same(X.feet(b), s); same(X.shapeOf(X.feetOf(X.inCircle(b))), s, 1e-5); }
  // directions: EF has y + z − x
  const way = (p, q) => Math.atan2(q[1] - p[1], q[0] - p[0]), [A, B, C] = tri, [, E, F] = f;
  near(Math.sin(way(E, F) - way(C, A) - way(A, B) + way(B, C)), 0, 1e-6);
  // both orders
  same(X.feet(X.arcs(s)), s);
  const k = s.findIndex((x) => x > 90);
  same(X.arcs(X.feet(s)), k < 0 ? s : s.map((x, j) => (j === k ? 180 - x : 90 - x)));
  // Morley's triangle and the resting triangle have parallel sides
  const meet = (p, u, q, v) => X.add(p, X.by(X.area(X.sub(q, p), v) / X.area(u, v), u)), r = (x) => X.dir((x * X.RAD) / 3);
  const Y = meet(C, X.mul(X.sub(A, C), r(s[2])), A, X.mul(X.sub(C, A), r(-s[0]))), Z = meet(A, X.mul(X.sub(B, A), r(s[0])), B, X.mul(X.sub(A, B), r(-s[1])));
  near(Math.sin(way(Y, Z) - way(B, C) - ((s[1] - s[2]) / 3) * X.RAD), 0, 1e-6);
  near(X.shapeOf([A, Z, Y])[1], 60 + s[1] / 3, 1e-6);
}
// the four centres of the touching circles have the same feet
for (let i = 0; i < 100; i++) {
  const [A, B, C] = X.inCircle(X.whole(shape(), 5)), a = X.len(X.sub(B, C)), b = X.len(X.sub(C, A)), c = X.len(X.sub(A, B));
  const mid = (x, y, z) => X.by(1 / (x + y + z), X.add(X.by(x, A), X.add(X.by(y, B), X.by(z, C))));
  const P = [mid(-a, b, c), mid(a, -b, c), mid(a, b, -c), mid(a, b, c)];
  for (const j of X.range(4)) for (const p of X.feetOf(P.filter((_, k) => k !== j))) near(Math.min(...[A, B, C].map((q) => X.len(X.sub(p, q)))), 0, 1e-6);
  assert.equal(X.letter(X.shapeOf(P.slice(0, 3))), "O");
}
// words
same(X.returning("OA"), [36, 72, 72]);
same(X.returning("AO"), [108, 36, 36]);
assert.equal(X.wordOf([36, 72, 72], 6), "OAOAOA");
// What the pieces say about rounded angles
assert.equal(X.told([89.99999999999999, 45, 45], 1), "about $89.99999999999999^\\circ,\\ 45^\\circ,\\ 45^\\circ$");
assert.equal(X.told([81.25, 33.75, 65], 2), "$81.25^\\circ,\\ 33.75^\\circ,\\ 65^\\circ$");
assert.equal(X.told([89.98481145, 61.70159, 28.31359855], 1), "about $89.98^\\circ,\\ 61.7^\\circ,\\ 28.31^\\circ$");
assert.equal(X.stop([89.99999999999999, 45, 45], 1e-7), "The angle at $A$ is just under $90^\\circ$, and so the drawing stops here.");
assert.equal(X.apart(0.0024), "about $0.0024^\\circ$");
assert.equal(X.apart(0), "$0^\\circ$");
assert.equal(X.say(-0.001, 1), "0");
// The letter is exact: an angle near 90 has one, and only the drawing stops there.
assert.equal(X.letter([89.99999995, 50.00000005, 40]), "O");
assert.equal(X.letter([89.99999995, 50.00000005, 40], 1e-7), "");
assert.equal(X.letter([90, 50, 40]), "");
assert.equal(X.wordOf([45, 67.5, 67.5], 6), "O");
assert.equal(X.wordOf([45, 70, 65], 6), "O");
const h = [180 / 7, 360 / 7, 720 / 7];
same([...X.feet(h)].sort((a, b) => a - b), h);
same(X.feet(h), [h[1], h[2], h[0]]);
for (const [n, all] of [[1, 1], [2, 7], [3, 43], [4, 211]]) {
  const found = words(n).map(X.returning).filter((s) => Math.min(...s) > 1e-6), key = new Set(found.map((s) => s.map((x) => x.toFixed(6)).join()));
  assert.equal(key.size, all);
  assert.equal(all, 4 ** n - 3 * 2 ** n + 3);
  // up to the names: feet after n steps are the same triangle in some order
  const names = new Set();
  for (const w of words(n)) for (const p of perms) {
    let s = [60, 60, 60];
    for (let k = 0; k < 60; k++) { s = [...w].reduceRight((t, l) => X.back(l, t), p.map((j) => s[j])); }
    if (Math.min(...s) > 1e-6) names.add([...s].sort((a, b) => a - b).map((x) => x.toFixed(6)).join());
  }
  assert.equal(names.size, 4 ** n - 2 ** n);
}
for (const w of words(3)) { const p = X.part(w).map(X.place); near(Math.abs(X.area(X.sub(p[1], p[0]), X.sub(p[2], p[0]))) / Math.abs(X.area(X.sub(X.CORNERS[1], X.CORNERS[0]), X.sub(X.CORNERS[2], X.CORNERS[0]))), 1 / 64); assert.equal(X.wordOf(X.middle(w), 3), w); }
{ // whole angles: never more than 14 shapes, and 14 for 1, 1, 178
  let most = 0;
  for (let a = 1; a < 179; a++) for (let b = 1; a + b < 180; b++) { const seen = new Set(); let s = [a, b, 180 - a - b]; while (!seen.has(s.join())) { seen.add(s.join()); if (!X.letter(s)) break; s = X.feet(s); } most = Math.max(most, seen.size); if (a === 1 && b === 1) assert.equal(seen.size, 14); }
  assert.equal(most, 14);
}
for (const [t, n] of [[1 / 3, 6], [1 / 2, 3], [2 / 3, 2]]) { let z = [1, 0], c = 0; do { z = X.mul(z, X.turn(t)); c++; } while (X.len(X.sub(z, [1, 0])) > 1e-9); assert.equal(c, n); }
for (let q = 2; q < 14; q++) for (let p = 1; p < q; p++) if (![1 / 3, 1 / 2, 2 / 3].some((t) => Math.abs(t - p / q) < 1e-9)) { let z = [1, 0]; for (let c = 0; c < 200; c++) { z = X.mul(z, X.turn(p / q)); assert(X.len(X.sub(z, [1, 0])) > 1e-6); } }
// parts and cuts
for (let i = 0; i < 200; i++) {
  const t = [pt(), pt(), pt()], g = X.by(1 / 3, t.reduce(X.add)), T = t.map((p) => X.sub(p, g)), { P, Q } = X.parts(T), u = rnd(), c = X.cut(u, T), n = X.parts(c), l = X.lambda(u);
  X.fromParts(Q, P).forEach((p, k) => same(p, T[k]));
  same(n.Q, X.mul(l, Q));
  same(n.P, X.mul(X.conj(l), P));
  same(X.over(n.P, n.Q), X.mul(X.turn(u), X.over(P, Q)), 1e-5);
  X.cut(1 / 3, X.cut(1 / 3, T)).forEach((p, k) => same(p, X.by(-1 / 3, T[(k + 2) % 3])));
  X.cut(1 - u, c).forEach((p, k) => same(p, X.by(1 - 3 * u + 3 * u * u, T[(k + 1) % 3])));
  const [a, b, d] = c;
  [[a, d], [b, a], [d, b]].forEach(([p, q], k) => same(X.add(X.by(1 - u, p), X.by(u, q)), X.by(1 - 3 * u + 3 * u * u, T[k])));
}
same(X.turn(1 / 4), [11 / 14, (-5 * Math.sqrt(3)) / 14]);
same(X.turn(1 / 2), X.dir((-2 * Math.PI) / 3));
same(X.turn(1 / 3), X.dir(-Math.PI / 3));
{ let [a, b] = [2n, 11n]; for (let n = 1; n < 400; n++) { assert(b % 7n !== 0n); [a, b] = [b, 11n * b - 49n * a]; } }
// the skaters: no angular momentum on the way, for circles about the equilateral shape, and half the area
for (const rho of [0.2, 0.5, 0.9]) {
  const at = (x) => X.fromNumber(X.by(rho, X.dir(x))).map((p) => X.mul(X.dir(X.cat(rho, x)), p)), e = 1e-5;
  for (const x of [0.3, 2, 5]) near(at(x).reduce((s, p, k) => s + X.area(p, X.sub(at(x + e)[k], at(x - e)[k])) / (2 * e), 0), 0, 1e-7);
  const height = (1 - rho * rho) / (1 + rho * rho);
  near(X.cat(rho, 2 * Math.PI), (-2 * Math.PI * (1 - height)) / 2);
}
near(X.cat(0.5, 2 * Math.PI) / X.RAD, -72);
// bisectors, for two equal sides
for (let i = 0; i < 100; i++) {
  const u = rnd(0.05, 3.95), a = Math.sqrt(u), H = Math.sqrt(1 - u / 4), A = [0, H], B = [-a / 2, 0], C = [a / 2, 0], E = X.add(C, X.by(a / (a + 1), X.sub(A, C))), F = [-E[0], E[1]];
  const v = X.dot(X.sub(E, F), X.sub(E, F)) / X.dot(E, E), w = (z) => (z - 1) / (4 - z);
  near(v, 4 / (5 - u));
  near(w(v), w(u) / 4);
}
// Your turn and Still open
for (const [i, d] of [[30, 0.9375], [-60, -1.875]]) near(i / 32, d);
{ let s = [90, 30, 60]; for (let k = 0; k < 5; k++) s = X.arcs(s); assert.equal(X.wordOf(s, 9), "OOOOO"); }
{ let s = [90, 45, 45]; for (let k = 0; k < 5; k++) s = X.arcs(s); same(s, [59.0625, 60.46875, 60.46875]); }
// the nearest whole angles
assert.deepEqual(X.whole([100.1, 50.43, 29.47]), [100, 50, 30]);
for (let i = 0; i < 300; i++) { const s = shape(), t = X.whole(s), off = (r) => r.reduce((o, x, k) => o + (x - s[k]) ** 2, 0); assert.equal(t[0] + t[1] + t[2], 180); for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) { const r = [t[0] + a, t[1] + b, t[2] - a - b]; if (Math.min(...r) >= 1) assert(off(r) >= off(t) - 1e-9); } }
const round = (p, s) => { let t = s.map((x) => (x * 180) / p), n = 0; do { t = X.feet(t).map((x) => (Math.round((x * p) / 180) * 180) / p); n++; } while (t.some((x, k) => Math.abs(x - (s[k] * 180) / p) > 1e-6)); return n; };
assert.equal(round(7, [1, 2, 4]), 3);
assert.equal(round(5, [1, 2, 2]), 2);
{ // the share of the primes for which the powers of −2 run through all remainders except 0
  const N = 300000, least = new Uint32Array(N + 1);
  for (let i = 2; i <= N; i++) if (!least[i]) for (let j = i; j <= N; j += i) least[j] ||= i;
  const power = (b, e, p) => { let r = 1; for (b = ((b % p) + p) % p; e; e = Math.floor(e / 2)) { if (e % 2) r = (r * b) % p; b = (b * b) % p; } return r; };
  let all = 0, full = 0;
  for (let p = 5; p <= N; p++) if (least[p] === p) {
    all++;
    let m = p - 1, ok = true;
    while (m > 1 && ok) { const l = least[m]; ok = power(-2, (p - 1) / l, p) !== 1; while (m % l === 0) m /= l; }
    if (ok) full++;
  }
  assert.deepEqual([full, all], [9792, 25995]);
}
for (const p of [11, 13, 17, 19, 23]) assert(((p - 1) / 2) % round(p, [1, 2, p - 3]) === 0);
