// The mathematics of the text and of the pieces. Run by docs/proposals/inquiries/workshop/check.mjs.
import assert from "node:assert/strict";
import * as X from "./math.js";
const ok = (x, why) => assert.ok(x, why), same = (a, b) => assert.deepEqual(a, b);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i), prime = (n) => n > 1 && range(2, Math.floor(Math.sqrt(n))).every((d) => n % d), square = (n) => n >= 0 && Number.isInteger(Math.sqrt(n));
const free = (n) => range(2, Math.floor(Math.sqrt(n))).every((d) => n % (d * d));

// the table: nobody objects exactly if there is a solution; rules of the rows
const yes = (a, b) => !!X.solve(a, b);
const T = range(1, 30).map((a) => range(1, 30).map((b) => yes(a, b)));
for (const a of range(1, 30)) for (const b of range(1, 30)) { same(T[a - 1][b - 1], X.objectors(a, b).length === 0); same(T[a - 1][b - 1], T[b - 1][a - 1]); }
for (const a of range(1, 30)) for (const b of range(2, 15)) for (const c of range(2, Math.floor(30 / b))) { const t = T[a - 1]; if (t[b - 1] && t[c - 1]) ok(t[b * c - 1]); if (t[b - 1] !== t[c - 1]) ok(!t[b * c - 1], `${a} ${b} ${c}`); }
same(range(1, 15).filter((b) => T[1][b - 1]), [1, 2, 4, 7, 8, 9, 14]); same(range(1, 15).filter((b) => T[2][b - 1]), [1, 4, 6, 9, 13]); same(range(1, 30).filter((b) => T[5][b - 1]), [1, 3, 4, 9, 10, 12, 16, 19, 25, 27, 30]);
same([[3, 5], [3, 10], [2, 15], [2, 3], [2, 5], [2, 6]].map(([a, b]) => yes(a, b)), Array(6).fill(false)); same([yes(2, 18), yes(3, 78)], [true, true]);
for (const t of [[1, 2, 3, 1, 1, 2, 5], [2, 7, 1, 3, 4, 2, 1]]) { const [x, y, z, u, v, w, a] = t; same((z * z - a * x * x) * (w * w - a * u * u), (z * w + a * x * u) ** 2 - a * (z * u + x * w) ** 2); void y; void v; }
// where a prime can object: by brute force modulo p and p²
const bare = (a, b, c, p) => { const n = p * p; for (const x of range(0, n - 1)) for (const y of range(0, n - 1)) for (const z of range(0, 1)) if ((x % p || y % p || z % p) && X.mod(a * x * x + b * y * y - c * z * z, n) === 0) return true; for (const x of range(0, n - 1)) if (x % p && X.mod(a * x * x + b, n) === 0) return true; for (const z of range(0, n - 1)) for (const x of range(0, p - 1)) if (X.mod(a * x * x * p * p + b - c * z * z, n) === 0 || X.mod(a + b * x * x * p * p - c * z * z, n) === 0) return true; return false; };
for (const p of [3, 5, 7]) for (const [a, b, c] of [[1, 2, 3], [3, 5, 1], [3, 7, 1], [5, 7, 1], [2, 3, 5], [5, 2, 3], [7, 3, 2], [1, 1, 7], [7, 2, 5], [2, 11, 1]]) { const sq = (n) => X.isSquareMod(n, p), no = (a % p === 0 && !sq(b * c)) || (b % p === 0 && !sq(a * c)) || (c % p === 0 && !sq(-a * b)); same(bare(a, b, c, p), !no); }
for (const p of range(3, 60).filter(prime)) { const s = range(1, p - 1).filter((n) => X.isSquareMod(n, p)), n = range(1, p - 1).filter((k) => !X.isSquareMod(k, p)); same([s.length, n.length], [(p - 1) / 2, (p - 1) / 2]); ok(n.every((u) => n.every((v) => X.isSquareMod(u * v, p)))); }
// the theorem: all tidy trios up to 23, a solution with z < 2ab exactly if no odd prime objects
for (const a of range(1, 23).filter(free)) for (const b of range(a, 23).filter(free)) for (const c of range(1, 23).filter(free)) {
  if (X.gcd(a, b) > 1 || X.gcd(a, c) > 1 || X.gcd(b, c) > 1) continue;
  const silent = range(3, 23).filter(prime).every((p) => (a % p || X.isSquareMod(b * c, p)) && (b % p || X.isSquareMod(a * c, p)) && (c % p || X.isSquareMod(-a * b, p)));
  let found = false; for (let z = 1; z < 2 * a * b && !found; z++) for (let x = 0; a * x * x <= c * z * z; x++) { const r = c * z * z - a * x * x; if (r % b === 0 && square(r / b)) { found = true; break; } }
  same(found, silent);
  if (silent && X.objects(a * c, b * c, 2)) ok(false);
}
for (const [a, b, x, y, z] of [[3, 5, 1, 2, 3], [2, 7, 4, 1, 5]]) same(a * (x * z + b * y) ** 2 + b * (y * z - a * x) ** 2, (z * z + a * b) * (a * x * x + b * y * y));
for (const pair of X.PAIRS) { const d = X.drawers(pair); same(d.triples, d.list.reduce((s, l) => s + l.length, 0)); ok(d.triples > d.total && d.list.length <= d.total); for (const l of d.list) for (const u of l) for (const v of l) ok([0, d.total].includes(X.value(pair, u.map((e, i) => e - v[i]))) ); }
same([X.drawers([3, 13]).triples, X.drawers([3, 13]).total], [56, 39]); ok(X.drawers([3, 13]).list.some((l) => l.map(String).includes("0,0,0") && l.map(String).includes("1,1,4")));
// how full the table is
{ const P = range(3, 1000).filter(prime), N = 1000, sq = new Map(P.map((p) => [p, new Set(range(0, p - 1).map((i) => (i * i) % p))])), ps = range(0, N).map((n) => (n ? P.filter((p) => n % p === 0) : []));
  const bare2 = (n, p) => { let v = 0; while (n % p === 0) (n /= p), v++; return [v % 2, n]; };
  const no = (a, b, p) => { const [i, u] = bare2(a, p), [j, w] = bare2(b, p); let s = (i * j * (p - 1)) / 2; if (j && !sq.get(p).has(u % p)) s++; if (i && !sq.get(p).has(w % p)) s++; return s % 2 === 1; };
  const count = { 15: 0, 100: 0, 1000: 0 }; for (let a = 1; a <= N; a++) for (let b = 1; b <= a; b++) if (!ps[a].some((p) => no(a, b, p)) && !ps[b].some((p) => no(a, b, p))) for (const k of [15, 100, 1000]) if (a <= k) count[k] += a === b ? 1 : 2;
  same(count, { 15: 112, 100: 3529, 1000: 209354 });
  for (const p of [3, 5, 7]) { let k = 0; const n = p * p, once = (a) => a % p === 0 && a % n !== 0; for (const a of range(0, n - 1)) for (const b of range(0, n - 1)) if ((once(a) && !X.isSquareMod(b, p)) || (once(b) && !X.isSquareMod(a, p))) k++; same(k * p, (p - 1) ** 2 * n * n / n * n / n); } }
// pairs
for (const a of range(-30, 30)) for (const b of range(-30, 30)) if (a && b) ok(X.objectors(a, b).length % 2 === 0);
const who = (a, b) => X.objectors(a, b);
same([who(3, 5), who(2, 3), who(3, 7), who(-1, -1), who(6, 10), who(-6, -10), who(5, 7), who(-3, -1), who(-3, -7), who(2, 5), who(2, 15)], [[3, 5], [2, 3], [2, 7], [0, 2], [], [0, 3], [5, 7], [0, 3], [0, 3], [2, 5], [3, 5]]);
for (const p of range(3, 29).filter(prime)) for (const q of range(3, 29).filter(prime)) if (p !== q) { same(X.objects(p, q, 2), p % 4 === 3 && q % 4 === 3); same(X.isSquareMod(p, q) === X.isSquareMod(q, p), !(p % 4 === 3 && q % 4 === 3)); }
// 46, 59, 61
same(39 * 39, 46 + 59 * 25); ok(!X.isSquareMod(61, 23) && X.isSquareMod(59, 23) && X.isSquareMod(46, 59) && X.isSquareMod(46, 61)); same([2 * 46 * 61, 31 * 31, 46 + 6 * 59], [5612, 46 + 15 * 61, 400]);
same([...new Set(range(1, 22).map((i) => (i * i) % 23))].sort((a, b) => a - b), [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]);
// paper in space: the sheets, and a search for rectangles in three and four dimensions
for (const p of range(0, 3)) for (const q of range(0, 3)) for (const r of range(0, 3)) if (p + q + r) { const { v, w, k } = X.sheet([p, q, r]); same(v.reduce((s, x, i) => s + x * w[i], 0), 0); same(X.norm(w), k * X.norm(v)); ok(X.norm(v) > 0); }
const three = (n) => range(0, 9).some((x) => range(0, 9).some((y) => square(n - x * x - y * y))); same(range(1, 60).filter((n) => !three(n)), [7, 15, 23, 28, 31, 39, 47, 55, 60]);
for (const dim of [3, 4]) { const vs = range(0, 7 ** dim - 1).map((n) => range(0, dim - 1).map((i) => (Math.floor(n / 7 ** i) % 7) - 3)).filter((v) => X.norm(v)), small = vs.filter((v) => X.norm(v) <= 3 && v.find((x) => x) > 0), seen = new Set(); for (const v of small) for (const w of vs) if (X.norm(w) % X.norm(v) === 0 && v.reduce((s, x, i) => s + x * w[i], 0) === 0) seen.add(X.norm(w) / X.norm(v)); ok([...seen].every(three)); ok([1, 2, 3, 5, 6, 8].every((k) => seen.has(k)) && !seen.has(7)); }
// four and five unknowns
{ let bad = false; for (const x of range(0, 8)) for (const y of range(0, 8)) for (const z of range(0, 8)) for (const w of range(0, 8)) if ((x % 3 || y % 3 || z % 3 || w % 3) && X.mod(x * x + y * y - 3 * z * z - 21 * w * w, 9) === 0) bad = true; ok(!bad); }
same([1 + 10, 4 + 10], [11, 3 + 11]);
// no one objects, and no solution
for (const n of range(2, 400)) ok(X.rootOf(n) !== undefined, `${n}`);
same([...new Set(range(0, 16).map((x) => x ** 4 % 17))].sort((a, b) => a - b), [0, 1, 4, 13, 16]); ok(36 % 17 === 2 && !X.isSquareMod(3, 17) && (6 * 3) % 17 === 1);
for (const x of range(0, 200)) for (const z of range(0, 100)) { const v = x ** 4 - 17 * z ** 4; if (v > 0 && v % 2 === 0) ok(!square(v / 2)); }
for (const p of range(3, 400).filter(prime)) if (p !== 17) same(X.isSquareMod(17, p), X.isSquareMod(p, 17));
// circles: no square curvature in the picture of -3, 5, 8, 8
{ const todo = [[-3, 5, 8, 8]], seen = new Set(todo.map(String)), N = 3000, all = new Set([5, 8]); while (todo.length) { const q = todo.pop(); for (const i of [0, 1, 2, 3]) { const r = [...q]; r[i] = 2 * (q.reduce((a, b) => a + b) - q[i]) - q[i]; if (r[i] <= N && r[i] > q[i]) { all.add(r[i]); const k = `${[...r].sort((a, b) => a - b)}`; if (!seen.has(k)) { seen.add(k); todo.push(r); } } } } ok(all.size > 300 && ![...all].some(square)); }
// problems
for (const m of range(-3, 3)) for (const n of range(-3, 3)) if (m || n) { const len = (a, b) => a * a + a * b + b * b, t = ([a, b]) => [-b, a + b], a = t([m, n]), b = t(a), s = [a[0] + b[0], a[1] + b[1]]; same(len(...s), 3 * len(m, n)); same(2 * m * s[0] + m * s[1] + n * s[0] + 2 * n * s[1], 0); }
for (const [r, s] of [[1, 2], [0.5, 3]]) { const t = 14 / (r * r + s * s + 7); ok(Math.abs((t * r) ** 2 + (t * s) ** 2 + 7 * (1 - t) ** 2 - 7) < 1e-9); }
same([2, 3, 7, 11, 13, 17, 19, 23, 29].filter((q) => yes(5, q)), [11, 19, 29]); same([16, 64, 49], [5 + 11, 45 + 19, 20 + 29]);
