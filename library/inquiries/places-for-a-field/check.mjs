// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, ok = assert, near = (a, b, e = 1e-9) => ok(Math.abs(a - b) < e, `${a} ${b}`), Q2 = Math.SQRT2;

// dictionaries
same([0, 1, 2, 3, 4, 5, 6, 7].filter((b) => !X.wrong(b).length), [3, 5, 6]);
for (const M of [X.ADA, X.BEN]) for (let a = 1; a < 8; a++) ok([1, 2, 3, 4, 5, 6, 7].some((b) => M(a, b) === 1));
same([X.ADA(4, 2), X.ADA(X.ADA(2, 2), 4), X.ADA(3, 5)], [3, 6, 4]);
for (const b of [3, 5, 6]) same(new Set(X.dictionary(b)).size, 8), ok(X.dictionarySays(b).startsWith("All"));
for (let b = 0; b < 8; b++) for (let u = 0; u < 8; u++) for (let v = 0; v < 8; v++) ok(X.dictionary(b)[u ^ v] === (X.dictionary(b)[u] ^ X.dictionary(b)[v]));

// strips: the areas and shapes, and all roots on the right
const lists = [];
for (let a = 1; a <= 6; a++) { lists.push([a]); for (let b = 1; b <= 6; b++) { lists.push([a, b]); for (let c = 1; c <= 6; c++) { lists.push([a, b, c]); for (let d = 1; d <= 6; d++) lists.push([a, b, c, d]); } } }
for (const k of lists) {
  const e = X.equation(k), z = X.roots(e);
  ok(e.length === k.length + 1 && e.every(Number.isInteger));
  for (const [p, q] of z) ok(p > 1e-6, `${k}`);
  near(z.reduce((s, r) => s + r[0], 0), -e.at(-2) / e.at(-1), 1e-4);
  for (const r of X.real(k)) {
    near(X.value(e, r), 0, 1e-2);
    const t = X.tiles(k.map((c) => [c, 1]), r);
    same(t.length, k.reduce((a, b) => a + b));
    near(t.reduce((s, [, , w, h]) => s + w * h, 0), 1, 2e-3);
    for (const [x, y, w, h] of t) ok(w > 0 && h > 0 && x > -1e-3 && y > -1e-3 && x + w < 1.002 && y + h < 1.002), near(Math.min(w / h, h / w), Math.min(r, 1 / r), 1e-3);
  }
}
same(X.equation([1, 1, 1]), [-1, 2, -1, 1]);
near(X.real([1, 1, 1])[0], 0.5698, 1e-4), same(X.real([1, 1, 1]).length, 1);
ok(X.real([1, 3]).length === 0 && X.real([1, 4]).length === 1 && X.real([1, 5]).length === 2);

// the formula from the equation, with fractions as pairs of BigInt
const g = (a, b) => (b ? g(b, a % b) : a < 0n ? -a : a), F = (a, b = 1n) => { const d = g(a, b) * (b < 0n ? -1n : 1n); return [a / d, b / d]; };
const sub = (x, y) => F(x[0] * y[1] - y[0] * x[1], x[1] * y[1]), mult = (x, y) => F(x[0] * y[0], x[1] * y[1]), div = (x, y) => F(x[0] * y[1], x[1] * y[0]);
const chain = (P) => {
  const n = P.length - 1;
  let num = P.map((c, i) => ((n - i) % 2 ? F(0n) : F(c))), den = P.map((c, i) => ((n - i) % 2 ? F(-c) : F(0n))).slice(0, n), out = [];
  while (den.length) {
    const c = div(num.at(-1), den.at(-1));
    out.push(c);
    const rest = num.map((v, i) => (i ? sub(v, mult(c, den[i - 1])) : v));
    while (rest.length && rest.at(-1)[0] === 0n) rest.pop();
    [num, den] = [den, rest];
  }
  return out.map(([a, b]) => `${a}/${b}`);
};
same(chain([1n, -3n, 1n]), ["1/3", "3/1"]);
same(chain([2n, -4n, 1n]), ["1/4", "2/1"]);
same(chain([-3n, 3n, -3n, 1n]), ["1/3", "3/2", "2/3"]);
for (const [r, l] of [[(3 + Math.sqrt(5)) / 2, [1 / 3, 3]], [2 + Q2, [1 / 4, 2]], [1 + Math.cbrt(2), [1 / 3, 3 / 2, 2 / 3]]]) near(l.reduceRight((s, c) => c * r + (s ? 1 / s : 0), 0), 1);
// a product of random factors with roots on the right gives positive fractions
for (let t = 0; t < 200; t++) {
  let P = [1n];
  for (let i = 0; i < 1 + (t % 4); i++) {
    const a = BigInt(1 + Math.floor(Math.random() * 6)), b = BigInt(Math.floor(Math.random() * 6)), f = i % 2 ? [-a, 1n] : [a * a + b * b, -2n * a, 1n], q = Array(P.length + f.length - 1).fill(0n);
    P.forEach((u, m) => f.forEach((v, n) => (q[m + n] += u * v))), (P = q);
  }
  const c = chain(P);
  ok(c.length === P.length - 1 && c.every((v) => !v.startsWith("-") && !v.startsWith("0")), `${P} ${c}`);
}
// cuts
for (let h = 0; h <= 8; h++) {
  const c = X.cuts(h), r = h / 2 + Q2;
  same(!!c, h / 2 > Q2);
  if (!c) continue;
  const t = X.tiles(c, r);
  near(t.reduce((s, [, , w, y]) => s + w * y, 0), 1);
  for (const [x, y, w, u] of t) ok(x > -1e-9 && y > -1e-9 && x + w < 1 + 1e-9 && y + u < 1 + 1e-9), near(Math.max(w / u, u / w), r, 1e-6);
}
same(X.tiles(X.cuts(4), 2 + Q2).length, 6);

// squares
near((1 + Q2) ** 2 / 2 + 1.5, 3 + Q2);
same(X.between(12), true), same(X.between(3), false);
for (let k = 1; k <= 48; k++) { const t = k / 12, v = 1 / (2 * t); same(X.between(k), 3 - v * (t * t + 2) > 0); }
for (let a = 1; a < 30; a++) for (let b = 1; b * Q2 < a; b++) ok(Array.from({ length: 400 }, (_, i) => (i + 1) / 200).some((t) => (2 * t) / (t * t + 2) > b / a));
near(-1.7, ((-1.7 + 1) / 2) ** 2 + ((-1.7 - 1) / 2) ** 2 - 2 * ((-1.7 - 1) / 2) ** 2);

// posts, compared with a search through the grid
const search = (w, far) => { const out = []; for (let b = 0; b < far; b++) for (let a = 0; a < 2 * far; a++) { const v = a - b * Q2; if (v >= -1e-9 && v < w - 1e-9) out.push([a, b]); } return out.sort((p, q) => p[0] + p[1] * Q2 - q[0] - q[1] * Q2); };
same(search(1, 60).slice(0, 50), X.posts(50));
const wide = search(1.2, 80).slice(0, 80);
wide.slice(1).forEach(([a, b], i) => { const [c, d] = wide[i], v = c - d * Q2; same([a - c, b - d], v < 0.2 ? [1, 0] : v < Q2 - 1 ? [2, 1] : [1, 1]); });
const long = X.posts(20001).slice(1).map(([a], i, l) => a - (i ? l[i - 1][0] : 0) === 2);
near(long.filter(Boolean).length / 20000, Q2 - 1, 1e-3);
long.forEach((v, i) => { if (i > 1) ok(!(v && long[i - 1]) && (v || long[i - 1] || long[i - 2])); });
near(100 * (Q2 - 1), 41.42, 0.01);

// angles
const a = 2 * Math.cos(Math.PI / 9);
for (const r of [a, 2 - a * a, a * a - a - 2]) near(r ** 3 - 3 * r - 1, 0);
near(2 - a * a, 2 * Math.cos((7 * Math.PI) / 9)), near(a * a - a - 2, 2 * Math.cos((13 * Math.PI) / 9));
for (const s of [X.dictionarySays(2), X.stripsSay([1, 2], 0), X.stripsSay([1, 5], 1), X.cutsSay(1), X.cutsSay(4), X.quadrantSays(3), X.quadrantSays(12), X.windowSays(0), X.windowSays(1)]) ok(!/NaN|undefined/.test(s) && (s.match(/\$/g).length % 2 === 0), s), process.env.SAY && console.log(s);
