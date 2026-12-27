// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const word = (t) => t.split(" ").map((x) => (x.charCodeAt(0) - 96) * (x.length > 1 ? -1 : 1));

// the band: its parts fill it, and what is glued at the seam belongs to the same part
for (const flip of [false, true]) for (const h of [0.1, 1 / 3, 0.5, 0.8]) {
  const P = X.parts(h, flip);
  close(P.reduce((s, p) => s + p.width * p.rounds, 0), 1);
  const at = (v) => P.findIndex((p) => p.layers.some(([a, b]) => a < v && v < b));
  for (let v = 0.013; v < 1; v += 0.07) assert.equal(at(v), at(flip ? 1 - v : v));
  for (const v of [0, 0.3, 1]) X.band(1, v, flip).forEach((x, i) => close(x, X.band(0, flip ? 1 - v : v, flip)[i]));
}

// the screen: the same place, and a second twist takes the first back
for (let k = 0; k < 200; k++) {
  const p = [rnd() * 0.9, rnd(), 1, 1], q = X.wrap([p[0] + 1, p[1], 1, 1], "klein").at;
  close(q[0], p[0]), close(q[1], 1 - p[1]), assert.equal(q[3], -1);
  X.wrap([p[0] + 2, p[1], 1, 1], "klein").at.forEach((x, i) => close(x, p[i]));
  X.wrap([p[0] + 1, p[1] - 1, 1, 1], "torus").at.forEach((x, i) => close(x, p[i]));
}

// chords: the order does not matter, the name gives the notes, and a full turn of both comes back with d turned over half way
for (let k = 0; k < 300; k++) {
  const x = rnd(), y = rnd(), [m, d] = X.chord(x, y), [n, e] = X.chord(y, x);
  close(m, n), close(d, e), assert(m >= 0 && m < 0.5);
  const back = X.notes([m, d]).sort((a, b) => a - b), old = [x, y].sort((a, b) => a - b);
  close(back[0], old[0]), close(back[1], old[1]);
  const [m2, d2] = X.chord(x + 0.5, y + 0.5);
  close(m2, m), close(d2, 1 - d);
}

// rectangles: what is found is one, and something is found on each of many curves
let curves = 0, none = 0;
while (curves < 12) {
  const pts = Array.from({ length: 9 }, (_, i) => [0, 1].map((c) => (70 + 100 * rnd()) * (c ? Math.sin : Math.cos)((2 * Math.PI * i) / 9)));
  const g = X.curve(pts);
  if (X.crosses(Array.from({ length: 108 }, (_, j) => g(j / 108)))) continue;
  curves++;
  const all = X.rectangles(g);
  none += !all.length;
  for (const { t, p } of all) {
    p.forEach((q, i) => q.forEach((v, c) => close(v, g(t[i])[c])));
    const [a, b, c, d] = p, dot = (b[0] - a[0]) * (c[0] - b[0]) + (b[1] - a[1]) * (c[1] - b[1]);
    close(dot, 0, 0.02), close(a[0] + c[0], b[0] + d[0], 1e-4), close(a[1] + c[1], b[1] + d[1], 1e-4);
  }
}
assert.equal(none, 0);

// words: the examples of the text
const says = (t, n, what) => assert.deepEqual([X.number(word(t)), ...X.kind(word(t))], [2 - (what === "handle" ? 2 : 1) * n, n, what], t);
says("a a-", 0, "handle"), says("a a", 1, "twist"), says("a b a- b-", 1, "handle"), says("a b a- b", 2, "twist"), says("a b a b-", 2, "twist"), says("a b a b", 1, "twist");
says("a a b b", 2, "twist"), says("a b c a b c", 1, "twist"), says("a a b c b- c-", 3, "twist"), says("a b a- b- c d c- d-", 2, "handle"), says("a b c d a- b- c- d-", 2, "handle");
assert.equal(X.corners(word("a b c a b c")), 3), assert.equal(X.corners(word("a b a- b")), 1);

// every gluing of a square, and random longer words: the moves keep the number and the sides, and lead to twists or handles
const random = (n) => {
  const w = Array.from({ length: n }, (_, i) => [i + 1, rnd() < 0.5 ? i + 1 : -i - 1]).flat();
  for (let i = w.length - 1; i > 0; i--) { const j = int(i + 1); [w[i], w[j]] = [w[j], w[i]]; }
  return w;
};
const same = (u, v) => X.from(u, 0).length === v.length && v.some((_, i) => X.from(v, i).join() === u.join());
const alike = (u, v, t) => (assert.equal(X.number(u), X.number(v), t), assert.equal(X.twosided(u), X.twosided(v), t));
for (let k = 0; k < 3000; k++) {
  const w = random(2 + int(5)), c = 90, n = w.length;
  let i = int(n), j = int(n);
  if (Math.min(X.mod(i - j, n), X.mod(j - i, n)) > 1) {
    const [u, v] = X.cut(w, i, j, c), both = u.map(Math.abs).filter((x) => v.map(Math.abs).includes(x));
    for (const a of both) alike(w, X.paste(u, v, a), `${w} along ${a}`);
  }
  if (X.strike(w).length > 1) alike(w, X.strike(w), `strike ${w}`);
  const a = w.find((x) => w.indexOf(x) !== w.lastIndexOf(x));
  if (a) {
    const v = X.from(w, w.indexOf(a)), s = v.indexOf(a, 1), Xs = v.slice(1, s), Y = v.slice(s + 1), out = X.twistMove(w, a, c), want = [c, c, ...Y, ...X.back(Xs)];
    alike(w, want, "twist");
    assert(same(want, out) || same(X.back(want), out) || same(want, out.map((x) => (Math.abs(x) === c ? -x : x))) || same(X.back(want), out.map((x) => (Math.abs(x) === c ? -x : x))), `${w}: ${out} is not ${want}`);
  } else for (const x of w) {
    const v = X.from(w, w.indexOf(x)), e = v.indexOf(-x), b = v.slice(1, e).find((y) => !v.slice(1, e).includes(-y));
    if (!b) continue;
    const p = v.indexOf(b), q = v.indexOf(-b), [X1, Y1, Z, T] = [v.slice(1, p), v.slice(p + 1, e), v.slice(e + 1, q), v.slice(q + 1)];
    alike(w, [x, c, -x, ...Z, ...Y1, -c, ...X1, ...T], "handle, first half");
    alike(w, [-91, c, 91, -c, ...X1, ...T, ...Z, ...Y1], "handle");
    assert(same([x, c, -x, ...Z, ...Y1, -c, ...X1, ...T], X.handleMove(w, x, b, c)), `${w}`);
  }
  // a loose letter whose piece between holds only twists and handles can go
  const U = rnd() < 0.5 ? [81, 81] : [81, 82, -81, -82], R = rnd() < 0.3 ? [83, 83] : w;
  alike([80, ...U, -80, ...R], [...U, ...R], "not entangled");
}
alike(word("c c a b a- b-"), word("a a b b c c"), "a handle beside a twist");

// a twist or a handle has one corner, at its start and at its end
for (const w of ["a a b b c c", "a b a- b- c d c- d-", "a a b c b- c-"]) assert.equal(X.corners(word(w)), 1);

// the frame
let lowest = 9;
for (let k = 0; k < 4000; k++) {
  const s = (rnd() * 2 - 1) * Math.PI, t = (rnd() * 2 - 1) * Math.PI, { C, E } = X.arms(s, t), l2 = (C[0] - E[0]) ** 2 + (C[1] - E[1]) ** 2, f = X.F(s, t);
  close(l2, 3 + 2 * f), (lowest = Math.min(lowest, f));
  const D = X.top(s, t, 1);
  assert.equal(!!D, f <= 0.5);
  if (D) close(Math.hypot(D[0] - C[0], D[1] - C[1]), 1), close(Math.hypot(D[0] - E[0], D[1] - E[1]), 1);
  if (Math.abs(s - t) > Math.PI) assert(f <= -1 + 1e-9); // outside the hexagon
  else {
    let old = 3;
    for (let r = 0.02; r <= 1; r += 0.02) { const now = X.F(r * s, r * t); assert(now < old + 1e-12); old = now; }
  }
}
assert(lowest >= -1.5 && lowest < -1.499);
for (const [s, t] of X.rim) close(X.F(s, t), 0.5);

// the names of a note
assert.equal(X.names(1.2, 8, true).length, 7), close(X.gap(X.names(1.2, 8, true)), 1);
for (let n = 1; n < 24; n++) assert(X.gap(X.names(1, n + 1)) <= X.gap(X.names(1, n)) + 1e-8);
assert(X.gap(X.names(1, 24)) < 0.07);
for (let k = 0; k < 200; k++) {
  const r = rnd() * 3 + 0.1, q = 1 + int(50);
  assert(Math.abs(Math.floor(r * q) / q - r) < 1 / q);
}

// three notes: the three names of a chord, and the ways back to the notes
for (let k = 0; k < 200; k++) {
  const [p, q] = [rnd(), rnd()].sort((a, b) => a - b), x = rnd(), n = [p, q - p, 1 - q], m = x + (2 * n[0] + n[1]) / 3;
  const y = x + n[0], o = [n[1], n[2], n[0]];
  close(X.mod(y + (2 * o[0] + o[1]) / 3), X.mod(m + 1 / 3));
}

console.log("gluing-spaces: all numbers agree");
