// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
let seed = 7;
const rnd = (a = -1, b = 1) => a + ((b - a) * (seed = (seed * 48271) % 2147483647)) / 2147483647;
const conj = ([a, b]) => [a, -b], pt = () => [rnd(-3, 3), rnd(-3, 3)], TAU = 2 * Math.PI;

for (let i = 0; i < 300; i++) {
  // ladder and board
  const phi = rnd(0, 7), q = rnd(-3, 8), { foot, top, mark } = X.ladder(phi, q), p = X.LADDER - q;
  near((mark[0] / p) ** 2 + (mark[1] / q) ** 2, 1);
  near(X.len(X.sub(mark, foot)), Math.abs(q));
  near(X.len(X.sub(mark, top)), Math.abs(p));
  const w = pt(), b = X.board(phi, w);
  X.onBoard(phi, b).forEach((x, k) => near(x, w[k]));
  // sum of two turns: half axes and nails, in every slanting position
  const beta = X.len(w), half = Math.atan2(w[1], w[0]) / 2, z = X.mul(b, X.dir(-half)), [a, c] = X.boardAxes(w);
  near((z[0] / a) ** 2 + (z[1] / c) ** 2, 1, 1e-6);
  const f = X.by(2 * Math.sqrt(X.ALPHA * beta), X.dir(half));
  near(X.len(X.sub(b, f)) + X.len(X.add(b, f)), 2 * a);
  const rim = X.mul(X.board(phi, X.by(X.ALPHA, X.dir(2 * half))), X.dir(-half));
  near(rim[1], 0);
  // the ball: conjugate half diameters, energy, area
  const A = pt(), B = pt(), t = rnd(0, 6), [l, s] = X.halves(A, B), P = X.place(1, A, B, t), V = X.speed(1, A, B, t);
  near(X.dot(P, P) + X.dot(V, V), l * l + s * s);
  near(Math.abs(X.area(P, V)), l * s, 1e-7);
  X.place(1, A, B, t + Math.PI / 2).forEach((x, k) => near(x, V[k]));
  // the square with the new clock obeys the law of the Sun, for a pull, a push and nothing
  for (const k of [1, 0, -1]) {
    const T = rnd(-1, 1), at = (t) => { const z = X.place(k, A, B, t), v = X.speed(k, A, B, t), zz = X.dot(z, z); return { w: X.square(z), v: X.by(2 / zz, X.mul(v, z)), zz, vv: X.dot(v, v) }; };
    const h = 1e-5, o = at(T), acc = X.by(1 / (2 * h * o.zz), X.sub(at(T + h).v, at(T - h).v)), mu = 2 * (k * o.zz + o.vv), r = X.len(o.w);
    if (r < 0.3) continue;
    const want = X.by(-mu / r ** 3, o.w);
    acc.forEach((x, j) => near(x, want[j], 1e-3 * (1 + Math.abs(mu))));
    near(X.dot(o.v, o.v) / 2 - mu / r, -2 * k, 1e-6);
    if (k > 0) {
      // the square of the ellipse: one focus at 0, half axes and period
      const a = (l * l + s * s) / 2, axis = X.range(2000).map((i) => X.place(1, A, B, (TAU * i) / 2000)).reduce((m, z) => (X.len(z) > X.len(m) ? z : m)), F = X.by((l * l - s * s) / (l * l), X.square(axis));
      near(r + X.len(X.sub(o.w, F)), 2 * a, 1e-3);
      near(X.clock(1, A, B, 0, Math.PI), TAU * Math.sqrt(a ** 3 / mu), 1e-6);
    }
    if (k < 0) {
      const Ap = X.by(0.5, X.add(A, B)), Bm = X.by(0.5, X.sub(A, B)), F = X.by(4, X.mul(Ap, Bm));
      near(X.len(X.sub(o.w, F)) - r, mu / 2, 1e-6);
    }
  }
}
const ex = (t) => X.add(X.by(2, X.dir(t)), X.dir(-t));
for (const t of X.range(20)) { const w = X.square(ex(t)); near(((w[0] - 4) / 5) ** 2 + (w[1] / 3) ** 2, 1); near(X.len(w) + X.len(X.sub(w, [8, 0])), 10); }
for (const y of [-3, 0.4, 2]) { const w = X.square([1, y]); near(X.len(w), 2 - w[0]); }
const ts = X.ticks(1, [1.9, 0], [0.4, 1.1], 0, Math.PI, 24), all = X.clock(1, [1.9, 0], [0.4, 1.1], 0, Math.PI, 2000);
ts.forEach((t, i) => near(X.clock(1, [1.9, 0], [0.4, 1.1], 0, t), (all * i) / 24, 1e-3));
assert.equal(ts.length, 24);

// the fountain, with H = 1 and 2H − y, and the throws around the Sun
for (let i = 0; i < 300; i++) {
  const a = rnd(0.1, 1.4), x = rnd(0.01, 3), y = X.flat(a, x), F = X.flatFocus(a);
  near(X.len(X.sub([x, y], F)), 1 - y, 1e-6);
  near(X.len(F), 1);
  assert(Math.hypot(x, y) <= 2 - y + 1e-9);
  // aim: the least H for Q is (|Q| + y)/2, and its direction halves the angle
  const Q = [rnd(0.2, 2), rnd(-1, 1.5)], H = (X.len(Q) + Q[1]) / 2, up = (Math.atan2(Q[1], Q[0]) + Math.PI / 2) / 2, p2 = Math.cos(up) ** 2;
  near(Math.tan(up) * Q[0] - Q[0] ** 2 / (4 * H * p2), Q[1], 1e-6);
  const d = rnd(0.2, 2.9), f = X.sunFocus(d), o = X.orbit(f, X.SUN.a), T = [X.SUN.r, 0];
  near(X.len(X.sub(T, f)), 2);
  for (const v of o) { near(X.len(v) + X.len(X.sub(v, f)), 4, 1e-6); assert(X.len(v) + X.len(X.sub(v, T)) <= 6 + 1e-6); }
  // the throw really leaves in the direction d: its line makes equal angles with the ways to the foci
  const e1 = X.by(-1 / 2, T), e2 = X.by(1 / 2, X.sub(f, T)), u = X.dir(d);
  near(X.dot(e1, u), -X.dot(e2, u));
}
near(Math.sqrt(9 - 1), Math.sqrt(8));

// the disc: the crease touches the ellipse in P, and the velocities lie on a circle
for (const i of X.range(72)) {
  const f = X.fold((i * Math.PI) / 36), S = [0, 0];
  near(f.r + X.len(X.sub(f.P, f.F)), 10);
  near(X.len(X.sub(f.P, f.F)), X.len(X.sub(f.P, f.G)));
  near(X.area(f.P, f.v), 1);
  near(X.len(X.sub(f.v, X.by(1 / 18, [0, -8]))), 10 / 18);
  const u = X.by(1 / X.len(f.d), f.d), h = Math.abs(X.dot(f.M, u)), h2 = Math.abs(X.dot(X.sub(f.M, f.F), u));
  near(h * h2, 9);
  for (const e of X.crease(f)) near(X.len(X.sub(e, S)), 10), near(X.len(X.sub(e, f.F)), X.len(X.sub(e, f.G)), 1e-6);
}
near(X.len(X.fold(Math.PI).v) / X.len(X.fold(0).v), 9);

// the board: three sightings, and the shadow has a focus at 0
for (const [x, y] of [[3, 4], [-3, 4], [0, -2]]) near(Math.hypot(x, y), 3 + y / 2);
for (const y of [6, -2]) near(Math.abs(y), 3 + y / 2);
for (const t of X.range(12)) { const r = X.lidR(2, 0.5, t), w = X.by(r, X.dir(t)), a = 2 / 0.75; near(r, 2 + 0.5 * w[0]); near(r + X.len(X.sub(w, [2 * a * 0.5, 0])), 2 * a); }
// the ellipse that turns: r″ = (κ²L² )/r³ − μ/r² with L = 1
for (const m of [96, 80]) {
  const t = 1.3, h = 1e-3, k = m / 100, r = (x) => X.rosette(m, x), s = (x) => 1 / r(x);
  near((s(t + h) + s(t - h) - 2 * s(t)) / (h * h), k * k * (1 - s(t)), 1e-4);
  near(X.rosette(m, TAU * X.rounds(m)), X.rosette(m, 0));
}
assert.deepEqual([96, 80, 99].map(X.rounds), [25, 5, 100]);

// Your turn
for (let i = 0; i < 50; i++) { // the disc in the ring, rolled in small steps
  const w = pt(), phi = rnd(0, 6), n = 4000;
  let turn = 0;
  for (let j = 0; j < n; j++) turn += phi / n - (5 * (phi / n)) / 2.5;
  near(turn, -phi, 1e-6);
}
near(2.5 ** 1.5, 3.95, 1e-2); near(2.5 ** 1.5 / 2, 1.98, 1e-2); near(Math.sqrt(1.6), 1.26, 1e-2); near((2.5 ** 1.5 / 16) * 360, 89, 1e-2);
for (let i = 0; i < 100; i++) { // the circle through the centre of the pull
  const a = pt(), v = pt(), inv = (z) => X.by(1 / X.dot(z, z), conj(z)), T = rnd();
  const at = (t) => { const u = X.add(a, X.by(t, v)), uu = X.dot(u, u); return { w: inv(u), uu, d: X.by(-1, X.mul(v, X.mul(conj(u), conj(u)))) }; };
  const o = at(T), h = 1e-5;
  if (o.uu < 0.3) continue;
  const acc = X.by((o.uu * o.uu) / (2 * h), X.sub(at(T + h).d, at(T - h).d)), want = X.by(-2 * X.dot(v, v) / X.len(o.w) ** 6, o.w);
  acc.forEach((x, j) => near(x, want[j], 1e-4 * (1 + X.len(want))));
}
// the push: the sentence of the piece agrees with the sign of the strength, and the squares of a push
for (let i = 0; i < 300; i++) {
  const A = [1.9, 0], B = [rnd(-2, 2), rnd(-2.6, 2.6)], m = X.dot(B, B) - X.dot(A, A), says = X.squareWords(-1, A, B);
  if (Math.abs(X.area(A, B)) < 0.05) { assert(says.includes("line through the Sun")); continue; }
  assert(says.includes(m > 0.06 ? "is pulled" : m < -0.06 ? "bends the other way" : "straight line"));
  const z = X.place(-1, A, B, 0.7), v = X.speed(-1, A, B, 0.7);
  near(X.dot(v, v) - X.dot(z, z), m, 1e-6);
}
for (let i = 0; i < 200; i++) { // the board and its conic, in both directions; the focus of a throw; the starting point of the velocities
  const e = rnd(0, 2), q = rnd(0.5, 3), t = rnd(0, 7), r = X.lidR(q, e, t);
  if (Math.abs(e - 1) > 0.05 && r < 50) { const a = q / Math.abs(1 - e * e), f = e < 1 ? 2 * a * e : -2 * a * e, d = X.len(X.sub(X.by(r, X.dir(t)), [f, 0])); near(d, e < 1 ? 2 * a - r : 2 * a + r, 1e-6); }
  const A = pt(), B = pt(), mu = 2, L = X.area(A, B), r0 = X.len(A), n = X.by(1 / r0, [-A[1], A[0]]), C = X.sub(B, X.by(mu / L, n));
  if (Math.abs(L) > 0.1) near(X.dot(B, B) - (2 * mu) / r0, X.dot(C, C) - (mu / L) ** 2, 1e-6);
}
near(4.5 ** 2 - 1.5 ** 2, 18);
