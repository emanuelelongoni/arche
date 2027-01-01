// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const words = (w) => (assert(typeof w === "string" && !/NaN|undefined|null|Infinity/.test(w), w), assert.equal((w.match(/\$/g) ?? []).length % 2, 0, w), w);
const sum = (a) => a.reduce((x, y) => x + y, 0), range = (n) => Array.from({ length: n }, (_, i) => i), { sqrt, abs, cos, sin, tan, PI } = Math;

// clones
{
  let s = X.begin(false);
  for (const f of ["0,0", "1,0", "1,1", "0,1"]) s = X.split(s, f);
  assert(X.MARKED.every((f) => !s.has(f)) && s.size === 5), assert.match(X.cloneWords(s, 4), /All three marked fields are free/);
  const w = (t) => sum([...t].map((f) => 2 ** -sum(f.split(",").map(Number)))), six = (t) => [...t].some((f) => sum(f.split(",").map(Number)) <= 2);
  for (const three of [false, true]) for (let r = 0; r < 300; r++) {
    let t = X.begin(three);
    for (let k = 0; k < 40; k++) { const n = X.split(t, [...t][Math.floor(rnd() * t.size)]); if (typeof n === "string") words(n); else t = n; words(X.cloneWords(t, k)); close(w(t), three ? 2 : 1); assert(six(t)); if (three) assert(X.MARKED.some((f) => t.has(f))); else for (const c of [0, 1]) assert.equal([...t].filter((f) => f.split(",")[c] === "0").length, 1); }
  }
  // every position that up to nine moves reach within the fields that are drawn
  for (const three of [false, true]) { let all = new Map([[[...X.begin(three)].sort().join(), X.begin(three)]]), free = false; for (let k = 0; k < 9; k++) { const next = new Map(); for (const t of all.values()) for (const f of t) { const n = X.split(t, f); if (typeof n !== "string") next.set([...n].sort().join(), n); } all = next; for (const t of all.values()) free ||= X.MARKED.every((f) => !t.has(f)); } assert.equal(free, !three); }
  close(sum(range(60).map((d) => (d + 1) / 2 ** d)), 4), close(sum(range(60).filter((d) => d >= 3).map((d) => (d - 1) / 2 ** d)), 0.75), close(1 + 2 / 2 + 3 / 4 + 4 / 8, 3.25);
}

// bottles
for (const { w, c } of X.WALLS) { const v = X.BOTTLES.map((b) => X.measure(w, [b[1], b[2]])); assert.equal(Math.max(...v), c), assert.equal(v.filter((x) => x === c).length, 2); }
for (const i of range(25)) for (const j of range(20)) {
  const p = [i / 2, j / 2], s = X.shares(p), v = X.wall(p);
  assert(!s === !!v), words(X.mixWords(p));
  if (s) { close(sum(s.map((x) => x[1])), 1); for (const c of [1, 2]) close(sum(s.map(([k, a]) => a * X.BOTTLES[k][c])), p[c - 1]); }
}
assert.deepEqual(X.shares([6, 6]).map(([k, s]) => [X.BOTTLES[k][0], +s.toFixed(9)]), [["water", 0.333333333], ["currant", 0.666666667]]);
close(X.measure([-1, 7], [4, 8.5]), 55.5), assert.match(X.mixWords([4, 8.5]), /54.*55\.5/), assert(X.wall([4, 9]) && X.shares([5, 3]));

// the baker
for (const i of range(41)) for (const j of range(41)) { const x = i / 10, y = j / 10; if (2 * x + y <= 4 && x + 2 * y <= 4) assert(x + y <= 8 / 3 + 1e-9); }

// fingers
close(X.average(7 / 12), 1 / 12), close(X.average(0.5), -0.5);
for (const i of range(121)) { assert(X.average(i / 120) <= 1 / 12 + 1e-12); const q = 7 / 12; for (const r of X.WIN) close(r[0] * q + r[1] * (1 - q), 1 / 12); }
{ // always one, always two and taking turns lose, against the one who watches the last 60 moves
  for (const plan of [() => 0, () => 1, (i) => i % 2]) { const m = []; let s = 0; for (let i = 0; i < 100; i++) { const a = plan(i); s += X.WIN[a][X.answer(X.habit(m.slice(-60)))]; m.push(a); } assert(s < -150, s); }
  for (const k of [25, 30, 35, 42]) { let s = 0; for (let i = 0; i < 400000; i++) s += X.WIN[rnd() * 60 < k ? 0 : 1][X.answer(k / 60)]; assert(abs(s / 400000 - X.average(k / 60)) < 0.02); }
}
words(X.fingerWords(0, 0, null)), words(X.fingerWords(1, -2, [0, 0])), words(X.fingerWords(2, 0, [0, 1])), words(X.fingerWords(3, 1, [1, 0]));

// wells
for (let r = 0; r < 200; r++) {
  const A = range(r % 2 ? 3 : 6).map(() => [rnd() * 8, rnd() * 5]), { at, arrows } = X.best(A);
  for (const c of [0, 1]) assert(abs(sum(arrows.map((e) => e[c]))) < 1e-12);
  arrows.forEach((e) => assert(Math.hypot(...e) <= 1 + 1e-9));
  assert(abs(X.along(at, A, arrows) - X.total(at, A)) < 1e-6);
  for (let k = 0; k < 40; k++) { const P = [rnd() * 8, rnd() * 5]; assert(X.total(P, A) >= X.total(at, A) - 1e-6), assert(abs(X.along(P, A, arrows) - X.along(at, A, arrows)) < 1e-9), assert(X.along(P, A, arrows) <= X.total(P, A) + 1e-9); }
  words(X.townWords(at, A.slice(0, 3), arrows)), words(X.townWords(at, A.slice(0, 3), null));
}
{ const A = [[0, 0], [4, 0], [2, 0.5]]; assert.deepEqual(X.best(A).at, A[2]); }
for (const A of [[[40, 180], [390, 140], [350, 200]], [[25, 25], [35, 25], [25, 35]], [[25, 25], [675, 25], [350, 212.6]], [[25, 25], [675, 25], [350, 212.7]]]) { // nearly 120 degrees, in the units of the picture
  const { at, arrows } = X.best(A); for (const P of [[25, 25], [675, 415], at]) { const l = X.along(P, A, arrows); assert(l <= X.total(P, A) + 1e-9), assert(X.total(at, A) - l < 1e-6); } }

{ // villages on whole units, also close together: the arrows show the whole length, and their number does not change with the well
  const near = (v, d, a, b) => Math.min(b, Math.max(a, Math.round(v + d * (2 * rnd() - 1))));
  for (let r = 0; r < 3000; r++) {
    const c = [25 + 650 * rnd(), 25 + 390 * rnd()], d = [2, 20, 200, 700], A = range(3).map(() => { const s = d[Math.floor(4 * rnd())]; return [near(c[0], s, 25, 675), near(c[1], s, 25, 415)]; }), { at, arrows } = X.best(A), l = X.shadow(A, arrows);
    assert(abs(X.total(at, A) - l) < 1e-6, `${JSON.stringify(A)} ${X.total(at, A) - l}`), assert(abs(X.along([100, 180], A, arrows) - l) < 1e-9);
  }
  const A = [[25, 25], [25, 25 + 1e-10], [675, 25]], { at, arrows } = X.best(A); assert(X.total(at, A) - X.shadow(A, arrows) < 1e-6 && X.shadow(A, arrows) > 650 - 1e-6);
  // 4.625 kilometres both ways, and the computer misses one of them by a hair
  const H = [[50, 50], [250, 260], [250, 340]], h = X.best(H); assert.deepEqual(words(X.townWords(H[1], H, h.arrows, 80)).match(/\d\.\d\d/g), ["4.63", "4.63"]);
  const B = [[25, 25], [40, 45], [55, 65]], e = X.best(B).arrows, last = (P) => X.townWords(P, B, e, 80).split("Measured")[1]; for (let y = 25; y <= 415; y++) assert.equal(last([100, y]), last([100, 175]));
}

// rain
{ const T = range(27).map((i) => 25 + 25 * i), n = T.filter((x) => x > 137 && x <= 563).length;
  for (let r = 0; r < 300; r++) { const pts = [[137, 200], ...range(3).map(() => [15 + 670 * rnd(), 15 + 370 * rnd()]), [563, 200]]; assert.equal(sum(T.map((x) => X.passes(pts, x))), n), assert(X.netLength(pts) >= 426), words(X.rainWords(pts, T)); } }
// the saddle: the equation, by differences
{ const h = 1e-4, W = (x, y) => sqrt(1 + tan(x) ** 2 + tan(y) ** 2), F = (x, y) => -tan(x) / W(x, y), G = (x, y) => tan(y) / W(x, y);
  for (let r = 0; r < 200; r++) { const x = 2.4 * rnd() - 1.2, y = 2.4 * rnd() - 1.2; assert(abs((F(x + h, y) - F(x - h, y) + G(x, y + h) - G(x, y - h)) / 2 / h) < 1e-5); } }

// road
for (const k in X.GAMES) for (const n of [3, 5, 9, 17, 33]) {
  const { at, first, second, value } = X.plans(k, n), f = X.GAMES[k].f;
  close(sum(first), 1), close(sum(second), 1), assert([...first, ...second].every((p) => (k === "root" ? p > 0 : p >= 0))), words(X.roadWords(k, n));
  for (const y of at) assert(sum(at.map((x, i) => first[i] * f(x, y))) >= value - 1e-9), assert(sum(at.map((x, i) => second[i] * f(y, x))) <= value + 1e-9);
}
{ const p = X.plans("root", 33).first; for (const i of range(16)) assert(p[i] > p[i + 1]); }
{ // the smallest disc: three hiding places on the unit circle, against random places for digging
  const a = [0.3, 2.2, 4.4].map((t) => [cos(t), sin(t)]), D = (u, v) => u[0] * v[1] - u[1] * v[0], l = [D(a[1], a[2]), D(a[2], a[0]), D(a[0], a[1])], s = sum(l), L = l.map((x) => x / s);
  assert(L.every((x) => x > 0)); for (let r = 0; r < 500; r++) { const x = [3 * rnd() - 1.5, 3 * rnd() - 1.5]; assert(sum(a.map((p, i) => L[i] * Math.hypot(p[0] - x[0], p[1] - x[1]))) >= 1 - 1e-12); } }

// two out of one
for (const s of "aAbB") {
  const all = X.words(5), m = new Set(X.moved(s, 5)), b = new Set(X.branch(X.INV[s], 5));
  assert(all.every((w) => m.has(w) !== b.has(w)) && m.size + b.size === all.length), words(X.treeWords(s, true)), words(X.treeWords(s, false));
}
assert.equal(X.words(6).length, 1 + 4 * (3 ** 6 - 1) / 2), assert.equal(new Set(X.words(6).map((w) => X.spot(w).join())).size, X.words(6).length);
{ let c = 0; const share = {}; for (let i = 1; i < 2e6; i++) { c += `${i}`[0] === "1"; if (i === 999999 || i === 1999999) share[i] = c / i; } close(share[999999], 1 / 9, 1e-5), close(share[1999999], 5 / 9, 1e-5); }

// whole things, squares
{ const can = range(60).filter((t) => range(20).some((i) => t >= 4 * i && (t - 4 * i) % 7 === 0)); assert.deepEqual(range(20).filter((t) => can.includes(t)), [0, 4, 7, 8, 11, 12, 14, 15, 16, 18, 19]), assert(range(60).filter((t) => t > 17).every((t) => can.includes(t))); }
for (let r = 0; r < 500; r++) {
  const x = 4 * rnd() - 2, y = 4 * rnd() - 2, M = x ** 4 * y ** 2 + x ** 2 * y ** 4 - 3 * x * x * y * y + 1;
  assert(M >= -1e-12), close((x * x + y * y + 1) * M, (x * x * y - y) ** 2 + (x * y * y - x) ** 2 + (x * x * y * y - 1) ** 2 + (x * y ** 3 - x ** 3 * y) ** 2 / 4 + 0.75 * (x * y ** 3 + x ** 3 * y - 2 * x * y) ** 2, 1e-8);
  close((x * x + y * y + 1) * M, x ** 6 * y ** 2 + 2 * x ** 4 * y ** 4 + x ** 2 * y ** 6 - 2 * x ** 4 * y ** 2 - 2 * x ** 2 * y ** 4 - 3 * x * x * y * y + x * x + y * y + 1, 1e-8);
}

// the four problems
{ const s = (sqrt(5) - 1) / 2; let all = 0; for (let k = 5; k < 120; k++) for (let x = -120; x <= 120; x++) all += s ** (k + abs(x)); close(all, 1, 1e-9), close((1 + s) / (1 - s), (1 + s) / s ** 2); }
{ const m2 = (p) => p(-1) - 2 * p(0) + p(1), m3 = (p) => p(1) - 2 * p(0.5) + 2 * p(-0.5) - p(-1); for (let r = 0; r < 50; r++) { const [b, c, d] = [rnd(), rnd(), rnd()]; close(m2((x) => x * x + b * x + c), 2), close(m3((x) => x ** 3 + b * x * x + c * x + d), 1.5); }
  for (const i of range(201)) { const x = -1 + i / 100; assert(abs(x * x - 0.5) <= 0.5 + 1e-12 && abs(x ** 3 - 0.75 * x) <= 0.25 + 1e-12); } }
{ const w = X.words(9), at = (n) => w.filter((x) => x.length === n).length; close(at(9) / w.length, 2 / 3, 1e-3); }
close(X.plans("root", 3).first[0], 0.387, 1e-3);
assert.deepEqual(X.BOTTLES.map(([, a, b]) => 7 * b - a - 54), [-54, -50, 0, 0]), close(7 * 8.5 - 4 - 54, 1.5);
