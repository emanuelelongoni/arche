// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, mod = (a, n) => ((a % n) + n) % n;

// colouring 0 ... 35: closing under the sums, then a good colouring is that of one prime or of 0
for (let g = 1; g <= X.TOP; g++) { const red = new Set(Array.from({ length: X.TOP + 1 }, (_, n) => n).filter((n) => n % g === 0)); let prime = g > 1; for (let d = 2; d * d <= g; d++) if (g % d === 0) prime = false; assert.equal(X.wrong(red) === null, prime || g > X.TOP, `${g}`); }
assert.equal(X.wrong(new Set([0])), null), assert(X.wrong(new Set([0, 6]))), assert(X.wrong(new Set([0, 1]))), assert(X.wrong(new Set()));

// all colourings of small finite rings, by trying all subsets: clocks, and pairs of hours
const count = (els, add, mul, zero, one) => { const out = []; for (let s = 0; s < 1 << els; s++) { const red = (x) => (s >> x) & 1; if (!red(zero) || red(one)) continue; let ok = true; for (let a = 0; ok && a < els; a++) for (let b = 0; ok && b < els; b++) { if (red(a) && red(b) && !red(add(a, b))) ok = false; if (red(mul(a, b)) !== (red(a) || red(b) ? 1 : 0)) ok = false; } if (ok) out.push(s); } return out; };
const primes = (n) => { const l = []; for (let p = 2; n > 1; p++) if (n % p === 0) { l.push(p); while (n % p === 0) n /= p; } return l; };
for (let n = 2; n <= 14; n++) { const c = count(n, (a, b) => (a + b) % n, (a, b) => (a * b) % n, 0, 1); assert.equal(c.length, primes(n).length); same(c, primes(n).map((p) => Array.from({ length: n }, (_, x) => (x % p ? 0 : 1 << x)).reduce((s, v) => s + v, 0)).sort((a, b) => a - b)); }
{ const A = 4, B = 3, e = (x, y) => x + A * y, pr = (v) => [v % A, Math.floor(v / A)]; assert.equal(count(12, (u, v) => { const [a, b] = pr(u), [c, d] = pr(v); return e((a + c) % A, (b + d) % B); }, (u, v) => { const [a, b] = pr(u), [c, d] = pr(v); return e((a * c) % A, (b * d) % B); }, 0, e(1, 1)).length, 2); }

// lines and stations: elements agree at the stations; parts of the map
for (let s = 0; s < 512; s++) {
  const links = [0, 1, 2].map((a) => [0, 1, 2].map((t) => !!((s >> (3 * a + t)) & 1))), v = [1.1, -0.7, 0.6], f = X.element(links, v, [0.3, 0.5, -1]);
  links.forEach((l, a) => l.forEach((on, t) => on && assert(Math.abs(f[a](t + 1) - v[t]) < 1e-9)));
  // number of parts by merging
  const part = [0, 1, 2]; for (let k = 0; k < 3; k++) for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) if ([0, 1, 2].some((t) => links[a][t] && links[b][t])) { const m = Math.min(part[a], part[b]); part[a] = part[b] = m; }
  assert.equal(X.pieces3(links), new Set(part).size);
}

// collapse for whole numbers; the pairs of the piece can be solved with its sliders
for (let x = 1; x <= 80; x++) for (let y = 1; y <= 80; y++) { const [m, b] = X.solve(x, y); assert.equal(Number((BigInt(y) ** BigInt(m) * (1n + BigInt(b) * BigInt(y))) % BigInt(x)), 0); }
for (const [x, y] of [[12, 10], [35, 6], [72, 30], [50, 20]]) { const [m, b] = X.solve(x, y); assert(m <= 4 && Math.abs(b) <= 12, `${x} ${y} ${m} ${b}`); assert.equal(X.left(x, y, m, b) % x === 0, true); assert(X.left(x, y, 0, 0) % x !== 0); }

// shapes with few dots: how many, and how many without three dots one above the other
const shapes = (n) => { const P = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) P.push([i, j]); const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])) : [[]]), all = perms([...Array(n).keys()]), seen = new Map(); for (let s = 0; s < 1 << P.length; s++) { const has = (a, b) => P.some(([i, j], k) => i === a && j === b && (s >> k) & 1); let ok = true, three = false; for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) if (has(a, b) && has(b, c)) { three = true; if (!has(a, c)) ok = false; } if (!ok) continue; const name = all.map((p) => P.filter((_, k) => (s >> k) & 1).map(([a, b]) => `${p[a]}${p[b]}`).sort().join()).sort()[0]; seen.set(name, three); } return [seen.size, [...seen.values()].filter((t) => !t).length]; };
same([2, 3, 4].map(shapes), [[2, 2], [5, 4], [16, 9]]), assert.equal(X.SHAPES.length, 5);
console.log("spectrum: all right");
