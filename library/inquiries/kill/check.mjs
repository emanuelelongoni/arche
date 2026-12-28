// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual;

// pennies: every position that eighteen moves can touch, on a longer strip
{
  const M = 11, key = (a) => a.join(), at = (n) => Array.from({ length: M + 1 }, (_, k) => +(k === n));
  let seen = new Map([[key(at(1)), 0]]), now = [at(1)], d = 0;
  while (!seen.has(key(at(7)))) {
    d++;
    const next = [];
    for (const a of now) for (let n = 1; n < M; n++) for (const way of [1, -1]) {
      if (way > 0 ? !a[n] : !(a[n - 1] && a[n + 1])) continue;
      const b = a.map((v, k) => (k === n ? v - way : Math.abs(k - n) === 1 ? v + way : v));
      if (b.reduce((s, v) => s + v) <= 10 && !seen.has(key(b))) seen.set(key(b), d), next.push(b);
    }
    now = next;
  }
  assert.equal(d, 18);
}
const way = "s1 s2 s3 m1 s4 m2 s5 m3 m2 s6 s5 m3 s6 m4 s7 m5 m6 m7".split(" ").map((w) => [+w[1], w[0] === "s" ? 1 : -1]);
{ let a = X.start(); for (const [n, w] of way) assert(X.may(a, n, w, false)), (a = X.move(a, n, w)); assert(X.solved(a)); }
same([1, 2, 3, 4, 5, 6, 7].map((n) => way.filter((w) => w[0] === n).reduce((s, w) => s + w[1], 0)), [0, -1, -1, 0, 1, 1, 0]);
for (const four of [[[6, 1], [5, 1], [3, -1], [2, -1]], [[2, -1], [3, -1], [5, 1], [6, 1]]]) assert(X.solved(four.reduce((a, [n, w]) => X.move(a, n, w), X.start())));
for (const w of [[1, 1, 0, -1, -1, 0], [1, 0, -1, -1, 0, 1]]) for (let n = 1; n < 50; n++) assert.equal(w[n % 6], w[(n - 1) % 6] + w[(n + 1) % 6]);
const mul = (p, q) => p.reduce((s, a, i) => (q.forEach((b, j) => (s[i + j] = (s[i + j] ?? 0) + a * b)), s), []);
same(mul([0, -1, -1, 0, 1, 1], [1, -1, 1]), [0, -1, 0, 0, 0, 0, 0, 1]);
// a friend's penny on place 2: from 0 and 2 to 6 and 2
{ const a = Array(12).fill(0); a[0] = a[2] = 1; let b = X.move(a, 1, -1); for (const [n, w] of way) b = X.move(b, n, w), assert(b.every((v) => v >= 0)); b = X.move(b, 7, 1); for (const [n, w] of [...way].reverse()) b = X.move(b, n + 1, -w), assert(b.every((v) => v >= 0)); same(b, a.map((_, k) => +(k === 2 || k === 6))); }

// the altitudes, with whole numbers
const r = () => Math.floor(Math.random() * 99) - 49, dot = (u, v) => u[0] * v[0] + u[1] * v[1], sub = (u, v) => [u[0] - v[0], u[1] - v[1]];
for (let i = 0; i < 500; i++) { const [a, b, c, h] = [0, 0, 0, 0].map(() => [r(), r()]); assert.equal(dot(sub(h, a), sub(b, c)) + dot(sub(h, b), sub(c, a)) + dot(sub(h, c), sub(a, b)), 0); }

// bars
same(X.free([]), [25, 26, 25, 24]);
{ const bars = []; for (const across of [true, false]) for (let y = 0; y < 10; y++) for (let x = 0; x < 10; x++) if (X.fits(bars, [x, y, across])) bars.push([x, y, across]); const f = X.free(bars); assert.equal(f.reduce((a, b) => a + b), 100 - 4 * bars.length); assert(f.every((v) => v === f[0] || Math.abs(v - f[0]) <= 2)); }
{ const pow = (k) => [[1, 0], [0, 1], [-1, 0], [0, -1]][k % 4], sum = (n) => Array.from({ length: n }, (_, k) => pow(k)).reduce((a, b) => [a[0] + b[0], a[1] + b[1]]); same(sum(4), [0, 0]), same(sum(10), [1, 1]), same(sum(6), [1, 1]); }

// nets
const colourings = (net) => { let k = 0; for (let v = 0; v < 3 ** net.at.length; v++) if (!X.clashes(net, net.at.map((_, i) => Math.floor(v / 3 ** i) % 3)).length) k++; return k; };
same(X.NETS.map((n) => colourings(n)), [6, 0, 120, 0]);
same(X.NETS.map((n) => [n.at.length, n.lines.length]), [[6, 12], [6, 10], [10, 15], [7, 11]]);

// purses
const best = [0];
for (let v = 1; v <= 200; v++) best[v] = 1 + Math.min(...X.WORTH.filter((c) => c <= v).map((c) => best[v - c]));
const two = [];
for (let c = 0; c < 6; c++) for (let n = 0; n < 5; n++) for (let d = 0; d < 5; d++) for (let q = 0; q < 2; q++) {
  const p = [c, n, d, q], e = [...X.ends(p, X.RULES)], size = c + n + d + q;
  assert.equal(e.length, 1), assert.equal(e[0].split(",").reduce((s, v) => s + +v, 0), best[X.worth(p)]);
  if (X.ends(p, X.RULES.slice(0, 3)).size > 1) two.push([size, String(p)]);
}
two.sort((a, b) => a[0] - b[0]);
assert.equal(two[0][1], "0,2,2,0"), assert(two[1][0] > 4);
{
  const rules = [[[3, 0, 0], [0, 1, 0]], [[1, 1, 0], [0, 0, 1]], [[2, 0, 1], [0, 2, 0]], [[0, 3, 0], [1, 0, 2]]], least = [0];
  for (let v = 1; v < 60; v++) least[v] = 1 + Math.min(...[1, 3, 4].filter((c) => c <= v).map((c) => least[v - c]));
  const end = (p) => { const n = rules.filter(([t]) => t.every((k, i) => p[i] >= k)); return n.length ? new Set(n.flatMap(([t, g]) => [...end(p.map((k, i) => k - t[i] + g[i]))])) : new Set([p.join()]); };
  for (let a = 0; a < 6; a++) for (let b = 0; b < 5; b++) for (let c = 0; c < 4; c++) { const e = [...end([a, b, c])]; assert.equal(e.length, 1), assert.equal(e[0].split(",").reduce((s, v) => s + +v, 0), least[a + 3 * b + 4 * c]); }
}

// tables with the square 0, tried on clocks; and the path
for (const n of [2, 3, 4, 5, 6, 8, 9, 12]) for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) for (let d = 0; d < n; d++) {
  if ((a * a + b * c) % n || (b * (a + d)) % n || (c * (a + d)) % n || (b * c + d * d) % n) continue;
  assert.equal((a + d) ** 3 % n, 0);
  if ([2, 3, 5].includes(n)) assert.equal((a + d) % n, 0);
}
for (let i = 0; i < 200; i++) { const x = r(), y = r(), z = r(); assert.equal((x ** 3 - y * z) ** 2 - x * (x ** 5 - 2 * x * x * y * z + z ** 3), y * y * z * z - x * z ** 3); }
for (let w = 0; w <= 10; w++) { let k = 0; for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) for (let l = 0; l < 4; l++) if (3 * i + 4 * j + 5 * l === w) k++; assert.equal(k, [1, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2][w]); }
for (let s = -4; s < 5; s++) for (let t = -4; t < 5; t++) { const [a, b, c, d] = [s ** 4, s ** 3 * t, s * t ** 3, t ** 4]; assert(a * d === b * c && b ** 3 === a * a * c && c ** 3 === b * d * d && a * c * c === b * b * d); }

// pegs
assert.equal(X.HOLES.length, 33);
same(X.HOLES.filter(([i, j]) => (i + j) % 3 === 0 && (i - j) % 3 === 0).map(String).sort(), ["0,0", "3,0", "-3,0", "0,3", "0,-3"].sort());
{ const c = [0, 0, 0]; for (const [i, j] of X.HOLES) c[(i + j + 6) % 3]++; same(c, [11, 11, 11]); }
{ const full = new Set(X.HOLES.map(String)); full.delete("0,0"); assert.equal(X.HOLES.flatMap((h) => X.jumps(full, h)).length, 4); }
assert.equal(6 * 6 - 35, 1);

// soldiers, power sums, the root of two and the root of three
{ const x = (Math.sqrt(5) - 1) / 2; let s = 0; for (let j = 0; j < 90; j++) for (let i = -90; i <= 90; i++) s += x ** (5 + j + Math.abs(i)); assert(Math.abs(s - 1) < 1e-9 && s < 1); }
for (let i = 0; i < 100; i++) { const [x, y, z] = [r(), r(), r()]; assert.equal(x ** 3 + y ** 3 + z ** 3 - 3 * x * y * z, (x + y + z) * (x * x + y * y + z * z - x * y - x * z - y * z)); }
for (const a of [1, -1]) for (const b of [1, -1]) { const x = a * Math.SQRT2, y = b * Math.sqrt(3), s = x + y; assert(Math.abs(s ** 4 - 10 * s * s + 1) < 1e-9 && Math.abs(s ** 3 - 11 * x - 9 * y) < 1e-9); }
for (let a = 0; a < 72; a++) { let p = 1, z = false; for (let k = 0; k < 9; k++) (p = (p * a) % 72), (z ||= p === 0); assert.equal(z, a % 6 === 0); }
