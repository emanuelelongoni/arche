// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { add, sub, mul, conj, size } = X.C, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), nearC = (a, b, e = 1e-9) => assert(size(sub(a, b)) < e, `${a} is not ${b}`);
const rnd = (() => { let s = 4711; return (a = 0, b = 1) => ((s = (s * 48271) % 2147483647), a + ((b - a) * s) / 2147483647); })();
const pi = Math.PI, ln2 = Math.log(2), cis = (t) => [Math.cos(t), Math.sin(t)], exp = ([x, y]) => mul([Math.exp(x), 0], cis(y)), pow = (w, n) => { let p = [1, 0]; for (let k = 0; k < Math.abs(n); k++) p = mul(p, w); return n < 0 ? X.div([1, 0], p) : p; };
const around = (f, c, r, n = 4096) => { let s = [0, 0]; for (let k = 0; k < n; k++) { const u = mul([r, 0], cis((2 * pi * k) / n)); s = add(s, mul(f(add(c, u)), mul([0, (2 * pi) / n], u))); } return s; };

// strings
const w2 = "lrLR";
assert.equal(X.pull(w2, "l"), ""), assert.equal(X.pull(w2, "r"), ""), assert.equal(X.tight(w2), w2);
const inv = (w) => [...w].reverse().map(X.back).join(""), com = (a, b) => a + b + inv(a) + inv(b), w3 = com(w2, "m"), w4 = com(w2, com("m", "n")), six = "lrmLRM";
assert.equal(w3.length, 10), assert.equal(w4.length, 16);
for (const [w, nails] of [[w3, "lrm"], [w4, "lrmn"]]) { assert.equal(X.tight(w), w); for (const k of nails) assert.equal(X.pull(w, k), ""); }
for (const k of "lrm") { assert.notEqual(X.pull(six, k), ""); for (const j of "lrm") if (j !== k) assert.equal(X.pull(X.pull(six, k), j), ""); }
for (const w of ["lrLRlrlRLL", "llrLRRLr"]) assert(X.tight(w) === w && !X.count(w, "l") && !X.count(w, "r") && !X.memory(w));
assert.equal(com(w2, "l"), "lrLRlrlRLL"), assert.equal(X.memory(w2), 1), assert.equal(X.memory("llrrLLRR"), 4), assert.equal(X.count("llrrLLRR", "l"), 0);
for (let t = 0; t < 200; t++) { const w = Array.from({ length: 12 }, () => "lLrR"[Math.floor(rnd(0, 3.999))]).join(""); assert.equal(X.memory(w), X.memory(X.tight(w))); }
// the same by letters that do not change places, up to length 8
const ring = (w, D) => { let p = { "": 1 }; for (const c of w) { const q = {}, x = c.toUpperCase() === "L" ? "X" : "Y", lower = c === c.toLowerCase(); for (const [m, v] of Object.entries(p)) for (let j = 0; j + m.length <= D && (!lower || j < 2); j++) { const k = m + x.repeat(j); q[k] = (q[k] ?? 0) + v * (lower ? 1 : (-1) ** j); } p = q; } return p; };
for (const w of [w2, "llrrLLRR", "lrLRlrlRLL", "llrLRRLr", "lRRlrrL"]) { const p = ring(w, 8), blocks = [...w.matchAll(/l+|L+|r+|R+/g)].map(([b]) => [b[0].toUpperCase() === "L" ? "X" : "Y", b.length * (b[0] === b[0].toLowerCase() ? 1 : -1)]); assert.equal(p.X ?? 0, X.count(w, "l")), assert.equal(p.Y ?? 0, X.count(w, "r")), assert.equal(p.XY ?? 0, X.memory(w)); if (blocks.length <= 8) assert.equal(p[blocks.map((b) => b[0]).join("")], blocks.reduce((s, b) => s * b[1], 1)); }

// what the string pays with the logarithm in the pocket, by walking
{
  const walk = (word) => { let z = [0.5, 0], L = [Math.log(0.5), 0], s = [0, 0]; const n = 20000; for (const c of word) { const o = c.toLowerCase() === "l" ? [0, 0] : [1, 0], dir = c === c.toLowerCase() ? 1 : -1, a0 = o[0] ? pi : 0; for (let i = 1; i <= n; i++) { const v = add(o, mul([0.5, 0], cis(a0 + (dir * 2 * pi * i) / n))), m = mul([0.5, 0], add(z, v)), d = sub(v, z), dl = X.div(d, m), mid = add(L, mul([0.5, 0], dl)); s = add(s, mul(X.div(mid, sub(m, [1, 0])), d)), (L = add(L, dl)), (z = v); } } return s; };
  nearC(walk(w2), [-4 * pi * pi, 0], 1e-4), nearC(walk("llrrLLRR"), [-16 * pi * pi, 0], 1e-3), nearC(walk("lL"), [0, 0], 1e-6);
}

// powers
for (const k of [-3, -2, -1, 0, 1, 2]) { nearC(around((z) => pow(z, k), [0, 0], 1), [0, k === -1 ? 2 * pi : 0]), nearC(X.cost(k, 2 * pi), [0, k === -1 ? 2 * pi : 0]); let s = [0, 0]; const n = 40000; for (let j = 0; j < n; j++) { const a = cis((1.3 * j) / n), b = cis((1.3 * (j + 1)) / n); s = add(s, mul(pow(cis((1.3 * (j + 0.5)) / n), k), sub(b, a))); } nearC(s, X.cost(k, 1.3), 1e-6); }

// all residues cancel
for (let t = 0; t < 40; t++) { const r = Array.from({ length: 2 + (t % 4) }, (_, i) => 2 * i + rnd()), n = r.length, c = rnd(0.5, 2), sum = (p) => r.reduce((s, a, i) => s + a ** p / X.slope(c, r, i), 0); for (let p = 0; p <= n - 2; p++) near(sum(p), 0, 1e-9); near(sum(n - 1), 1 / c, 1e-9), near(sum(n), r.reduce((a, b) => a + b) / c, 1e-8); const q = r.map((a) => a + 1); near(q.reduce((s, a, i) => s + 1 / (a * X.slope(1, q, i)), 0), -1 / X.poly(1, q, 0), 1e-9); }
near(1 / 3 - 4 / 2 + 16 / 6, 1);

// races
assert.deepEqual([0, 1, 2, 3, 4, 5, 6].map((n) => Number(X.races(n))), [1, 1, 3, 13, 75, 541, 4683]);
for (let n = 1; n <= 12; n++) assert.equal(Math.round(X.guess(n, 0)), Number(X.races(n))), near(X.guess(n, 3), Number(X.races(n)), n === 1 ? 0.01 : 1e-3);
{ let f = 1; const e = []; for (let n = 1; n <= 15; n++) e.push((f *= n) / (2 * pi) ** (n + 1)); assert(e.every((v) => v <= 0.23) && e[0] < 0.026 && 1.65 * 0.23 < 0.38); near(X.guess(10, 0), 102247563.005, 1e-3); near(Math.hypot(ln2, 2 * pi) / ln2, 9.12, 0.01); }
for (let N = 1; N < 4; N++) for (let i = 0; i <= 400; i++) { const R = (2 * N + 1) * pi, u = -R + (2 * R * i) / 400; for (const z of [[u, R], [u, -R], [R, u], [-R, u]]) assert(size(sub([2, 0], exp(z))) >= 1); }
{ const c = around((z) => X.div([1, 0], mul(sub([2, 0], exp(z)), pow(z, 6))), [0, 0], 0.5); near(c[1] / (2 * pi), 541 / 120, 1e-8); }

// the shower
for (const k of [0.3, 1, 1.5, 1.57, 2]) for (const t of [0.3, 1.7, 4.2, 9.6]) near((X.shower(k, t + 1e-5) - X.shower(k, t - 1e-5)) / 2e-5, -k * (t < 1 ? 1 : X.shower(k, t - 1)), 1e-4);
for (const t of [0, 0.4, 3]) near((-pi / 2) * Math.sin((pi / 2) * t), (-pi / 2) * Math.cos((pi / 2) * (t - 1)));
nearC(X.border(pi / 2, pi / 2), [0, 0]);
{ // zeros on the right, counted by a loop round a half disc
  const count = (k) => { const R = 12, n = 20000, f = (z) => add(z, mul([k, 0], exp([-z[0], -z[1]]))), at = (i) => (i < n ? mul([R, 0], cis(-pi / 2 + (pi * i) / n)) : [0, R - (2 * R * (i - n)) / n]); let s = 0; for (let i = 0; i < 2 * n; i++) { const q = X.div(f(at(i + 1)), f(at(i))); s += Math.atan2(q[1], q[0]); } return Math.round(s / (2 * pi)) + 0; };
  assert.deepEqual([0.3, 1, 1.56, 1.58, 2, 7].map(count), [0, 0, 0, 2, 2, 2]);
}
for (const v of [1.6, 2, 2.5, 3]) { const u = (-v * Math.cos(v)) / Math.sin(v), k = (v / Math.sin(v)) * Math.exp(u); assert(u > 0 && k > pi / 2), nearC(add([u, v], mul([k, 0], exp([-u, -v]))), [0, 0], 1e-9); }
assert(Math.abs(X.shower(1.5, 30)) < 0.7 && Math.abs(X.shower(2, 30)) > 100);

// dots
{
  let seen = 0;
  while (seen < 300) { const P = Array.from({ length: 3 + Math.floor(rnd(0, 3.99)) }, () => [Math.floor(rnd(0, 9.99)), Math.floor(rnd(0, 6.99))]); if (!X.simple(P)) continue; const Q = X.area(P) < 0 ? P.reverse() : P, s = X.survey(Q, 9, 6); near(s.sum, X.area(Q), 1e-9), near(s.inside + s.border / 2 - 1, X.area(Q)); seen++; }
  const zeta = (z, M = 60) => { let s = X.div([1, 0], z); for (let m = -M; m <= M; m++) for (let n = -M; n <= M; n++) if (m || n) { const w = [m, n]; s = add(s, X.div(mul(z, z), mul(mul(w, w), sub(z, w)))); } return s; }, z = [0.3, 0.2], a = zeta(z);
  nearC(sub(zeta(add(z, [1, 0])), a), [pi, 0], 0.01), nearC(sub(zeta(add(z, [0, 1])), a), [0, -pi], 0.01), nearC(zeta(mul([0, 1], z)), mul([0, -1], a), 1e-9);
}

// your turn
{ const S = (n) => { let s = 0; for (let j = 0; j < 4000; j++) s += (-1) ** j / (2 * j + 1) ** n; return s; }; near(S(3), pi ** 3 / 32, 1e-9), near(2 * 24 * (2 / pi) ** 5 * S(5), 5, 1e-9), near(48 * (2 / pi) ** 5, 5.019, 1e-3), near(2 * 720 * (2 / pi) ** 7 * S(7), 61, 1e-8); }
for (const s of [0.5, 1, 2]) assert(s * Math.exp(-s) <= 1 / Math.E + 1e-15);
near(209 / 335, 0.6238, 1e-4);
