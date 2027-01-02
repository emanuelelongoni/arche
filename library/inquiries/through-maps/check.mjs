// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const R = (n) => Array.from({ length: n }, (_, i) => i), eq = assert.equal, same = assert.deepEqual, rnd = (n) => Math.floor(Math.random() * n), key = String;
// tables
same(X.THINGS.map((t) => t.maps.length), [4, 10, 11]);
for (const { maps: M } of X.THINGS) { eq(new Set(M.map(key)).size, M.length); const t = X.table(M); assert(t.flat().every((v) => v >= 0)); M.forEach((f, i) => eq(t[i].every((v) => v === i), new Set(f).size === 1)); }
{ const up = X.maps(3, X.keeps([[0, 1], [0, 2]])), down = X.maps(3, X.keeps([[1, 0], [2, 0]])); same(up, down); }
{ const M = X.maps(3, X.keeps([[0, 1], [1, 2], [0, 2]])); eq(M.filter((e) => key(X.after(e, e)) === key(e)).length, 8); for (const z of R(3)) eq(M.some((f) => { const [x, y] = R(3).filter((v) => v !== z); return f[x] === f[y] && f[z] !== f[x]; }), z !== 1); }
// all orders on up to four points: an isomorphism of tables only for the same order or the reversed one; parts that look alike
const orders = (n) => { const P = R(n).flatMap((a) => R(n).filter((b) => b > a).map((b) => [a, b])); return R(2 ** P.length).map((v) => P.filter((_, i) => (v >> i) & 1)).filter((L) => L.every(([a, b]) => L.every(([c, d]) => b !== c || L.some(([e, f]) => e === a && f === d)))); };
const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
for (const n of [1, 2, 3, 4]) { const O = orders(n).map((L) => ({ L, M: new Set(X.maps(n, X.keeps(L)).map(key)) })); for (const p of O) for (const q of O) { if (p.M.size !== q.M.size) continue; for (const h of perms(R(n))) { const inv = h.map((_, i) => h.indexOf(i)), t = [...p.M].every((f) => { const g = f.split(",").map(Number); return q.M.has(key(R(n).map((y) => h[g[inv[y]]]))); }), S = new Set(q.L.map(key)), up = p.L.length === q.L.length && p.L.every(([a, b]) => S.has(key([h[a], h[b]]))), down = p.L.length === q.L.length && p.L.every(([a, b]) => S.has(key([h[b], h[a]]))); eq(t, up || down); } } }
for (const L of orders(4)) { const M = X.maps(4, X.keeps(L)), F = M.filter((e) => key(X.after(e, e)) === key(e)), lt = (a, b) => a === b || L.some(([c, d]) => c === a && d === b); if (L.length < 2) continue; for (const e of F) for (const g of F) { const A = [...new Set(e)], B = [...new Set(g)], iso = A.length === B.length && perms(B).some((b) => A.every((x, i) => A.every((y, j) => lt(x, y) === lt(b[i], b[j])))); eq(iso, M.some((a) => M.some((b) => key(X.after(b, a)) === key(e) && key(X.after(a, b)) === key(g)))); } }
// no fold onto the four outer points
{ const L = [[0, 2], [1, 2], [2, 3], [2, 4], [0, 3], [0, 4], [1, 3], [1, 4]], k = X.keeps(L); assert(![0, 1, 3, 4].some((m) => k([0, 1, m, 3, 4]))); }
// the chase: caught exactly if folded to a point, on the four networks and on random ones
same(X.NETS.map((n) => X.solve(n).some((l) => l.every(Number.isFinite))), [false, true, false, true]);
for (let t = 0; t < 1500; t++) { const n = 1 + rnd(7), net = { at: R(n), lines: R(n).flatMap((a) => R(n).filter((b) => b > a && Math.random() < 0.55).map((b) => [a, b])) }; eq(X.solve(net).some((l) => l.every(Number.isFinite)), X.foldAway(net) === 1); }
for (const [m, n] of [[2, 2], [3, 4], [5, 2]]) for (const king of [true, false]) { const F = R(m * n), d = (a, b) => [Math.abs((a % n) - (b % n)), Math.abs(Math.floor(a / n) - Math.floor(b / n))], net = { at: F, lines: F.flatMap((a) => F.filter((b) => b > a && (king ? Math.max(...d(a, b)) === 1 : d(a, b)[0] + d(a, b)[1] === 1)).map((b) => [a, b])) }; eq(X.solve(net).some((l) => l.every(Number.isFinite)), king); }
// rings in rings
for (let m = 3; m < 12; m++) for (let n = 3; n < 12; n++) { let S = new Set([0]); for (const _ of R(m)) S = new Set([...S].flatMap((x) => [(x + 1) % n, (x + n - 1) % n])); eq(S.has(0), m % 2 === 0 || (n % 2 === 1 && m >= n)); }
// weights
eq(X.TYPES.length, 11); same(X.TYPES.map(X.symmetries).sort((a, b) => a - b), [2, 2, 2, 4, 4, 6, 6, 8, 8, 24, 24]);
for (const t of X.TYPES) eq(R(64).filter((c) => X.type(c) === t).length, 24 / X.symmetries(t));
for (const n of [1, 2, 3, 4]) { const M = X.maps(n), S = perms(R(n)), left = new Set(M.map(key)); let w = 0, v = 0; for (const f of M) { if (!left.has(key(f))) continue; let s = 0; for (const b of S) { const g = Array(n); f.forEach((y, x) => (g[b[x]] = b[y])); left.delete(key(g)); if (key(g) === key(f)) s++; } w += 1 / s; if (new Set(f).size === n) v += 1 / s; } assert(Math.abs(w - n ** n / [1, 1, 2, 6, 24][n]) < 1e-9 && Math.abs(v - 1) < 1e-9); }
// the network that stands still
{ const A = R(8).map((v) => new Set(X.EIGHT.filter((l) => l.includes(v)).map(([a, b]) => (a === v ? b : a)))), homs = (k, join, off) => { let n = 0; const f = []; const go = (v) => { if (v === 8) return void n++; if (v === off) { f[v] = null; return go(v + 1); } for (const y of R(k)) if ([...A[v]].every((u) => u >= v || u === off || join(f[u], y))) { f[v] = y; go(v + 1); } f.length = v; }; go(0); return n; }; eq(X.EIGHT.length, 14); eq(homs(8, (a, b) => A[a].has(b)), 1); eq(homs(3, (a, b) => a !== b), 0); for (const v of R(8)) eq(homs(3, (a, b) => a !== b, v) > 0, v !== 1);
  ["-abacbca", "aa-abcbc", "aba-cbcb", "aaba-cbc", "aabac-bc", "aabacb-c", "aabacbc-"].forEach((c) => { const v = c.indexOf("-"); eq(X.wrong([...c], v).length, 0); }); same(A.map((s) => s.size), [3, 3, 4, 3, 4, 4, 4, 3]); }
console.log("through-maps: all right");
