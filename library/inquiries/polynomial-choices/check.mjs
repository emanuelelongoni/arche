// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, ok = assert, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const times = (a, b) => a.reduce((s, u, i) => (b.forEach((v, j) => (s[i + j] = (s[i + j] ?? 0) + u * v)), s), []);

// two questions: the second one is on the slider and gives the digits
for (const c of X.HIDDEN) {
  const s = X.value(c, 1);
  ok(s < 60), same(X.digits(X.value(c, s + 1), s + 1), c);
}
same(X.digits(4032, 10), [2, 3, 0, 4]), same(X.value([-4, -1, -2, 2], 10), 1786);

// one long number
ok(50203n ** 2n === 2520341209n), same(X.long([3, 2, 5], 2).square, [9, 12, 34, 20, 25]);
ok(X.long([3, 2, 5], 2).true && !X.long([3, 2, 5], 1).true);
for (let i = 0; i < 1000; i++) {
  const c = [i % 10, Math.floor(i / 10) % 10, Math.floor(i / 100)];
  for (const w of [1, 2, 3]) {
    const l = X.long(c, w), fits = l.square.every((a) => a < 10 ** w);
    ok(l.true === fits, `${c} ${w}`), same(l.square, times(c, c)), ok(w < 3 || fits);
    if (!fits) ok(X.longSays(c, w).includes("does not fit"));
  }
}
same([11 ** 2, 111 ** 2, 1111 ** 2, 111111 ** 2], [121, 12321, 1234321, 12345654321]);
const die = [1, 1, 1, 1, 1, 1], three = times(times(die, die), die);
same(three, [1, 3, 6, 10, 15, 21, 25, 27, 27, 25, 21, 15, 10, 6, 3, 1]);
ok(1001001001001001n ** 3n === three.reduceRight((s, a) => s * 1000n + BigInt(a), 0n));

// three products for four
for (let i = 0; i < 200; i++) { const [a, b, c, d] = [i % 7, i % 11, i % 13, i % 17]; ok(times([a, b], [c, d])[1] === (a + b) * (c + d) - a * c - b * d); }
same([47 * 63, 4 * 6, 7 * 3, 11 * 9, 2 ** 10, 3 ** 10, 4 ** 10], [2961, 24, 21, 99, 1024, 59049, 1048576]);

// fractions
for (const f of X.FRACTIONS) {
  const d = String((BigInt(f.a) * 10n ** 60n) / BigInt(f.b)).padStart(60, "0");
  same(X.pieces(f, 10), Array.from({ length: 10 }, (_, i) => +d.slice(i * f.width, (i + 1) * f.width)));
  ok(X.breaks(f, 120) > 3 && !X.breakSays(f, 120).includes("undefined"));
}
same(X.pieces(X.FRACTIONS[2], 9), [0, 1, 1, 2, 3, 5, 8, 13, 21]);
same(X.pieces(X.FRACTIONS[3], 102).slice(95), [95, 96, 97, 99, 0, 1, 2]);
same(X.breaks(X.FRACTIONS[3], 120), 98);
same(X.pieces({ a: 1001000, b: 997002999, width: 3 }, 8), [1, 4, 9, 16, 25, 36, 49, 64]);
ok(999 ** 3 === 997002999 && 99 ** 3 === 970299);

// books
ok(X.FIRST.length === 24);
for (let i = 0; i < 300; i++) for (const t of [X.change(X.FIRST, i, 7 * i), X.exchange(X.FIRST, i)]) {
  ok(t !== X.FIRST && t.length === 24 && /^[a-z ]+$/.test(t) && X.blind(X.FIRST, t).length <= 23);
}
ok(27n ** 10n > 200n * 10n ** 12n);
{
  const prime = (n) => { for (let d = 3n; d * d <= n; d += 2n) if (n % d === 0n) return false; return n % 2n === 1n; };
  ok(prime(1000000000039n));
}
{
  const s = 5, q = [...Array(s).keys()], f = (a, b, c, d) => (a * a + b * b) * (c * c + d * d) - (a * c - b * d) ** 2 - (a * d + b * c) ** 2;
  for (const a of q) for (const b of q) for (const c of q) for (const d of q) ok(f(a, b, c, d) === 0);
}

// remainders of dice
for (let k = 1; k <= 8; k++) {
  same(X.remains(k, 5), Array.from({ length: 5 }, (_, r) => (6 ** k - 1) / 5 + (r === k % 5)));
  ok(X.remains(k, 7)[0] === (6 ** k + 6 * (-1) ** k) / 7), ok(new Set(X.remains(k, 6)).size === 1);
}
same(X.remains(3, 5), [43, 43, 43, 44, 43]), ok(6 ** 10 > 6e7);
const subsets = (n, p) => { const c = Array(p).fill(0); for (let s = 0; s < 2 ** n; s++) { let t = 0; for (let i = 0; i < n; i++) if ((s >> i) & 1) t += i + 1; c[t % p]++; } return c[0]; };
same([subsets(10, 5), subsets(6, 3), subsets(14, 7)], [208, 24, (4 ** 7 + 24) / 7]);

// circles
same([X.way(-29, -1).back, X.way(-29, -1).way.map(X.frac)], [0, ["\\frac{-1}{4}", "\\frac{-7}{4}", "\\frac{5}{4}"].map((s) => s.replace("\\frac{-", "-\\frac{"))]);
same(X.way(-16, 0).way.length, 2), same([X.rule(-29), X.rule(0), X.rule(4)], ["X^2 - \\frac{29}{16}", "X^2", "X^2 + \\frac{1}{4}"]);
for (let i = 1; i < 30; i++) { const x = i / 7, y = -1 - x, c = -(x * x + x + 1); near(x * x + c, y), near(y * y + c, x); }
const lengths = new Map();
for (let k = -40; k <= 4; k++) for (let s = -10; s <= 10; s++) {
  const { way, back } = X.way(k, s);
  if (back === 0) (lengths.get(way.length) ?? lengths.set(way.length, []).get(way.length)).push([k, s]);
  if (back === 0 && k % 16 === 0) ok(way.length <= 2);
}
same([...lengths.keys()].sort(), [1, 2, 3]);
for (let a = -4; a <= 4; a++) for (let b = -4; b <= 4; b++) for (let c = -4; c <= 4; c++) for (let d = -4; d <= 4; d++) {
  const f = (x) => X.value([a, b, c, d], x), back = [];
  for (let x = -12; x <= 12; x++) {
    let y = x;
    for (let i = 1; i <= 6; i++) if (Math.abs((y = f(y))) > 1e6) break; else if (y === x) { ok(i <= 2, "a circle of whole numbers"); back.push(x); break; }
  }
  ok(!(c || d) || back.length <= (d ? 3 : 2));
}
const g = (x) => (-3 * x * x + 11 * x - 4) / 2;
same([g(1), g(2), g(3)], [2, 3, 1]);

// the order
const agree = [];
for (let c = -3; c <= 1; c += 0.5) for (let b = -4; b <= 1; b += 0.5) if (X.orderSays(c, b).startsWith("Now")) agree.push([c, b]);
same(agree, [[-2, -3], [0, 0]]);
const P = [[2], [0, 1]];
while (P.length < 12) { const n = times([0, 1], P.at(-1)); P.at(-2).forEach((v, i) => (n[i] -= v)); P.push(n); }
same([P[2], P[3], X.value(P[10], 4)], [[-2, 0, 1], [0, -3, 0, 1], 524174]);
for (let n = 1; n < 12; n++) for (const x of [0.7, 1.3, -1.1]) near(X.value(P[n], x + 1 / x), x ** n + x ** -n, 1e-6);
near((2 + Math.sqrt(3)) ** 10, 524173.999998, 1e-6), ok((2 - Math.sqrt(3)) ** 10 < 2e-6);
const seven = [1, 2, 4].map((k) => 2 * Math.cos((2 * Math.PI * k) / 7));
seven.forEach((v, i) => near(v * v - 2, seven[(i + 1) % 3]));
same(seven.map((v) => +v.toFixed(2)), [1.25, -0.45, -1.8]);

// lines on the plane with 25 points: 17 is the smallest number
const all = X.DIRECTIONS.map(X.lines);
for (const d of all) ok(d.length === 5 && new Set(d.flat()).size === 25);
{
  const bits = all.map((d) => d.map((l) => l.reduce((s, p) => s | (1 << p), 0))), count = (n) => { let c = 0; for (; n; n &= n - 1) c++; return c; };
  let few = 25;
  const go = (i, s) => (i === 6 ? (few = Math.min(few, count(s))) : bits[i].forEach((l) => go(i + 1, s | l)));
  go(0, 0), same(few, 17);
}
same([X.SEVENTEEN.length, new Set(X.SEVENTEEN).size, X.full(new Set(X.SEVENTEEN)).filter(Boolean).length], [17, 17, 6]);

// cards
let sets = 0;
for (let i = 0; i < 81; i++) for (let j = 0; j < i; j++) {
  const k = X.third(i, j), v = [i, j, k].map(X.card);
  ok(k !== i && k !== j && v[0].every((_, p) => [1, 3].includes(new Set(v.map((c) => c[p])).size))), sets++;
}
same(sets / 3, 1080);
const twenty = new Set(X.TWENTY);
ok(twenty.size === 20 && ![...X.closed(twenty)].some((c) => twenty.has(c)) && X.closed(twenty).size === 61);
ok(20 ** 0.25 > 2.11);
{
  let most = 0; // two properties: at most four
  const t = (a, b) => 3 * ((6 - Math.floor(a / 3) - Math.floor(b / 3)) % 3) + ((6 - (a % 3) - (b % 3)) % 3);
  for (let s = 0; s < 512; s++) { const l = [...Array(9).keys()].filter((i) => (s >> i) & 1); if (l.every((a) => l.every((b) => a === b || !l.includes(t(a, b))))) most = Math.max(most, l.length); }
  same(most, 4);
}
// four values
const h = (x) => 1 + (x - 1) * (x + 1) * (x + 2);
same([h(1), h(-1), h(-2), h(0)], [1, 1, 1, -1]);
