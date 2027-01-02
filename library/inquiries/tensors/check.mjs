// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const kron = (u, v) => u.flatMap((x) => v.map((y) => x * y));

// One toss and two values
for (let t = 0; t < 200; t++) { const [p, q] = [Math.random(), Math.random()].sort(), vp = [p, 1 - p], vq = [q, 1 - q]; if (q - p < 1e-3) continue;
  const h = kron(vp, vp).map((x, i) => ((1 - p) * kron(vq, vq)[i] - (1 - q) * x) / (q - p)), s = kron(vp, vp).map((x, i) => (q * x - p * kron(vq, vq)[i]) / (q - p)); near(h[3], -(1 - p) * (1 - q), 1e-9); near(s[0], -p * q, 1e-9); }

// Three tests
const tab = (g, k) => [[X.passed(g, [0, 1, ...k]), X.passed(g, [0, ...k]) - X.passed(g, [0, 1, ...k])], [X.passed(g, [1, ...k]) - X.passed(g, [0, 1, ...k]), X.passed(g, k) - X.passed(g, [0, ...k]) - X.passed(g, [1, ...k]) + X.passed(g, [0, 1, ...k])]].flat().map((x) => Math.round(1e6 * x) / 1e6);
assert.deepEqual(tab(X.groups, []), [250, 250, 100, 400]); assert.deepEqual(tab(X.groups, [2]), [170, 130, 50, 100]);
for (const l of [0.7, 0.2]) near((170 - 250 * l) * (100 - 400 * l) - (130 - 250 * l) * (50 - 100 * l), 0, 1e-9);
{ let n = 0; for (let i = 11; i <= 20; i++) for (let j = 0; j <= 9; j++) { const g = X.explain(i / 20, j / 20); for (const k of [[], [0], [1], [2], [0, 1], [0, 2]]) near(X.passed(g, k), X.passed(X.groups, k), 1e-6); if (Math.abs(X.passed(g, [1, 2]) - X.passed(X.groups, [1, 2])) < 0.6 && Math.abs(X.passed(g, [0, 1, 2]) - X.passed(X.groups, [0, 1, 2])) < 0.6) n++, assert.deepEqual([i, j], [16, 4]); } assert.equal(n, 1); }

// Loops and permutations
const perms = (m) => (m ? perms(m - 1).flatMap((p) => Array.from({ length: m }, (_, i) => [...p.slice(0, i), m - 1, ...p.slice(i)])) : [[]]);
for (let m = 1; m <= 6; m++) for (const n of [1, 2, 3, 5]) { let a = 0, b = 0, up = 1, down = 1; for (const p of perms(m)) { const c = X.loops(p).n; a += n ** c; b += (-1) ** (m - c) * n ** c; } for (let k = 0; k < m; k++) up *= n + k, down *= n - k; assert.equal(a, up); near(b, down); }
{ const n = 2, m = 3; for (const p of perms(m)) { let fix = 0; for (let w = 0; w < n ** m; w++) { const c = [w & 1, (w >> 1) & 1, (w >> 2) & 1]; fix += p.every((j, i) => c[i] === c[j]); } assert.equal(fix, n ** X.loops(p).n); } }

// Nets: all colourings, the number, and the sum over loops
for (const [name, want, number, take] of [["tetra", 6, 6, [1, 3]], ["prism", 6, 6, [6, 7, 8]], ["cube", 24, 24, [8, 9, 10, 11]], ["houses", 12, 0, [6, 7, 8]]]) {
  const net = X.nets[name], O = X.around(net), E = net.lines.length; let count = 0, re = 0;
  for (let c = 0; c < 3 ** E; c++) { const col = []; for (let k = 0, x = c; k < E; k++, x = Math.floor(x / 3)) col.push(1 + (x % 3)); let pow = 0; if (O.every((o) => { const s = X.sign(o.map((k) => col[k])); pow += s; return s; })) { count++; re += [1, 0, -1, 0][((pow % 4) + 4) % 4]; } }
  assert.equal(count, want); assert.equal(re, number);
  assert.equal(new Set(take.flatMap((k) => net.lines[k])).size, net.at.length);
  let sum = 0; const list = [];
  for (let s = 0; s < 1 << take.length; s++) { const par = Array.from({ length: E }, (_, k) => k), f = (k) => (par[k] === k ? k : f(par[k])); let j = 0;
    take.forEach((m, t) => { const ends = net.lines[m].map((v) => { const o = O[v], i = o.indexOf(m); return [o[(i + 1) % 3], o[(i + 2) % 3]]; }), x = (s >> t) & 1; j += x; const [[a, b], [c, d]] = ends; for (const [u, v] of x ? [[a, c], [b, d]] : [[a, d], [b, c]]) par[f(u)] = f(v); });
    const l = new Set(par.map((_, k) => k).filter((k) => !take.includes(k)).map(f)).size; list.push((-1) ** j * 3 ** l); sum += list.at(-1); }
  assert.equal(sum, number); const sorted = [...list].sort((a, b) => a - b); if (name === "tetra") assert.deepEqual(sorted, [-3, -3, 3, 9]); if (name === "houses") assert.deepEqual(sorted, [-27, -3, -3, -3, 9, 9, 9, 9]);
}

// Pascal's triangle and the dishes
for (const [p, k] of [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [3, 1], [3, 2], [3, 3], [5, 2]]) { const t = X.pascal(p ** k, p), at = (r, c) => t[r]?.[c] ?? 0; assert.equal(t.flat().filter((x) => x).length, ((p * (p + 1)) / 2) ** k); for (let r = 0; r < p ** k; r++) for (let c = 0; c < p ** k; c++) { let v = 1; for (let i = 0, R = r, C = c; i < k; i++, R = Math.floor(R / p), C = Math.floor(C / p)) v = (v * at(R % p, C % p)) % p; assert.equal(v, at(r, c)); } }
assert.equal(3 ** 20, 3486784401); assert.equal(20 * 2 ** 19, 10485760); assert.equal(2 ** 20, 1048576);
{ const n = 6, N = 1 << n, f = Array.from({ length: N }, () => Math.floor(10 * Math.random())), g = [...f]; let adds = 0; for (let i = 0; i < n; i++) for (let S = 0; S < N; S++) if ((S >> i) & 1) (g[S] += g[S ^ (1 << i)]), adds++; assert.equal(adds, n * 2 ** (n - 1));
  const bits = (x) => x.toString(2).replaceAll("0", "").length; for (let S = 0; S < N; S++) { let a = 0, b = 0; for (let T = 0; T < N; T++) if ((S & T) === T) (a += f[T]), (b += (-1) ** bits(S ^ T) * g[T]); assert.equal(a, g[S]); assert.equal(b, f[S]); } }
{ const t = X.pascal(16, 2), at = (r, c) => t[r][c] ?? 0; for (let r = 0; r < 16; r++) for (let c = 0; c < 16; c++) { let s = 0; for (let j = 0; j < 16; j++) s += at(r, j) * at(j, c); assert.equal(s % 2, +(r === c)); } }

// Letters
const most = (n) => { const V = []; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) V.push([i, j]); let best = 0; const go = (k, c) => { best = Math.max(best, k); if (k + c.length <= best) return; c.forEach((v, i) => go(k + 1, c.slice(i + 1).filter((w) => !X.near(n, v, w)))); }; go(0, V); return best; };
assert.equal(most(5), 5); assert.equal(most(6), 9);
for (const [n, s] of [[5, "00 12 24 31 43"], [7, "00 02 14 20 22 34 41 46 53 65"]]) { const W = s.split(" ").map((w) => [...w].map(Number)); W.forEach((v, i) => W.slice(i + 1).forEach((w) => assert(!X.near(n, v, w)))); assert.equal(W.length, n === 5 ? 5 : 10); }
{ const a = (Math.acos(5 ** -0.25) * 180) / Math.PI, u = [0, 1, 2, 3, 4].map((k) => X.rib(a, k)); near(a, 48, 0.05); u.forEach((v, i) => { near(X.dot(v, u[(i + 2) % 5]), 0); near(v[2] ** 2, 1 / Math.sqrt(5)); near(X.dot(v, v), 1); }); near(X.dot(kron(u[0], u[1]), kron(u[3], u[4])), X.dot(u[0], u[3]) * X.dot(u[1], u[4])); }
near(Math.sqrt(10), 3.1623, 1e-4); near(367 ** 0.2, 3.2578, 1e-4); near(134753 ** 0.1, 3.258, 1e-4); near((7 * Math.cos(Math.PI / 7)) / (1 + Math.cos(Math.PI / 7)), 3.3177, 1e-4);

// Problems
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (let m = 1; m < 9; m++) for (let n = 1; n < 9; n++) for (let k = 1; k < 9; k++) { let c = 0; for (let z = 0; z < k; z++) c += (m * z) % k === 0 && (n * z) % k === 0; assert.equal(c, gcd(gcd(m, n), k)); }
{ const [x, y, z] = [3, -5, 7]; assert.equal(24 * x * y * z, (x + y + z) ** 3 - (x + y - z) ** 3 - (x - y + z) ** 3 - (-x + y + z) ** 3); const l = [2, -3, 5, 7]; let s = 0; for (let b = 0; b < 16; b++) { const e = l.map((_, i) => ((b >> i) & 1 ? -1 : 1)); s += e.reduce((p, q) => p * q) * X.dot(e, l) ** 4; } assert.equal(s, 16 * 24 * l.reduce((p, q) => p * q)); }
