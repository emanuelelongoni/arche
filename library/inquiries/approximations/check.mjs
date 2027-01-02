// The mathematics of the text and of the pieces. Run by docs/proposals/inquiries/workshop/check.mjs.
import assert from "node:assert/strict";
import * as X from "./math.js";
const ok = (x, why) => assert.ok(x, why), same = (a, b) => assert.deepEqual(a, b), near = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) < e * Math.max(1, Math.abs(a), Math.abs(b)), `${a} ${b}`);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i), prime = (n) => n > 1 && range(2, Math.floor(Math.sqrt(n))).every((d) => n % d);

// the newspaper
same(range(1, 100).filter((n) => X.fits(n, 4).length), [43, 86]), same(X.fits(43, 4), [19]), same(X.fits(86, 4), [38]);
const band = (n, lo, hi) => range(0, 7 * n).some((k) => 10000 * k >= lo * n && 10000 * k < hi * n);
same(range(1, 90).filter((n) => band(n, 3635, 3645)), [11, 22, 33, 44, 55, 66, 77, 88]);
same(range(1, 100).filter((n) => !band(n, 51850, 51950)).length, 50); ok(!band(28, 51850, 51950)); ok(range(100, 400).every((n) => band(n, 51850, 51950)));
same(range(2, 100).filter(prime).length, 25), same(range(2, 100).filter(prime).reduce((a, b) => a + b), 1060);
// the simplest fraction
for (let lo = 10; lo <= 190; lo += 3) for (let gap = 1; gap <= 30; gap += 2) { const [p, q] = X.simplest(lo, lo + gap); for (const [a, b] of X.lit(lo, lo + gap, 40, 60)) ok(a >= p && b >= q, `${lo} ${gap}`); }
const first = (lo, hi) => { for (let n = 1; ; n++) { const k = Math.ceil(lo * n - 1e-12); if (k < hi * n - 1e-12) return [k, n]; } };
same(first(0.44185, 0.44195), [19, 43]), same(first(0.2835, 0.2845), [19, 67]);
for (const m of range(1, 40)) { same(first(1 / (m + 1) + 1e-9, 1 / m - 1e-9), [2, 2 * m + 1]); same(first(Math.sqrt(m * m + 1), m + 1 - 1e-9), [2 * m + 1, 2]); }
{ let c = 0; for (const b of range(1, 26)) for (const a of range(0, b - 1)) if (X.gcd(a, b) === 1) c++; ok(c <= 351); ok(Math.floor((7 / 26) * 1e6) === 269230); }
// remainders
const P = 10007; ok(prime(P) && prime(1009));
const euclid = (M, r, N) => { let u = [M, 0], v = [r, 1]; while (v[0] > N) { const c = Math.floor(u[0] / v[0]); [u, v] = [v, [u[0] - c * v[0], u[1] - c * v[1]]]; } return v; };
const rem = (x, M) => ((x % M) + M) % M, inv = (b, M) => { let u = [M, 0], v = [rem(b, M), 1]; while (v[0]) { const c = Math.floor(u[0] / v[0]); [u, v] = [v, [u[0] - c * v[0], u[1] - c * v[1]]]; } return rem(u[1], M); };
same([rem(3336 * 3, P), rem(7151 * 7, P), rem(-6671, P), inv(41, P), rem(22 * 6590, P), rem(-5 * 6590, P)], [1, 22, 3336, 6590, 4882, 7078]);
same(euclid(P, 7151, 70), [22, 7]), same(euclid(P, 4882, 70), [22, 41]), same(euclid(P, 7078, 70), [5, -41]), same(euclid(10000, 6342, 70), [22, 41]);
near(3 * (22 / 41) - 25 / 41, 1), near(7 * (22 / 41) + 10 / 41, 4);
for (const [M, N] of [[1009, 22], [P, 70], [1000, 22], [360, 13]]) { const seen = new Set(); for (const b of range(1, N)) for (const a of range(-N, N)) if (X.gcd(a, b) === 1 && X.gcd(b, M) === 1) { const r = rem(a * inv(b, M), M); ok(!seen.has(r)); seen.add(r); if (r) { const [s, t] = euclid(M, r, N); ok(s * b === t * a, `${a}/${b} mod ${M}`); } } if (M === P) ok(seen.size / M > 0.59 && seen.size / M < 0.61 && seen.size > 5900); }
same(X.HIDDEN.map((r) => { const b = range(1, 22).find((b) => Math.abs(X.hand(r, b)) <= 22); return [X.hand(r, b), b]; }), [[5, 13], [-17, 20], [19, 21]]);
// last digits
same(12345 * 66667, 823004115), same(3 * 2863311531, 2 * 2 ** 32 + 1), same((100 * 66667) % 1e5, 66700);
for (let n = 0; n < 1e5; n += 7) same((n * 66667) % 1e5 <= 33333, n % 3 === 0);
for (const a of [3, 7, 9, 11, 13]) { for (const [x, k] of X.lastSteps(a)) ok((BigInt(a) * x) % 10n ** BigInt(k) === 1n); near(X.firstSteps(a)[3], 1 / a, 1e-2); }
same(X.lastSteps(7).slice(0, 3).map(([x]) => Number(x)), [3, 43, 7143]), same(X.firstSteps(7).map((x) => +x.toFixed(8)), [0.1, 0.13, 0.1417, 0.14284777]);
same([41 * 61, 61 * (2 - 2501), 41 * 7561, 22 * 7561], [2501, -152439, 310001, 166342]);
// one list, two homes
same([0, 1, 2, 3].map(X.sum).map(([p, q]) => Number(p) / Number(q)), [1, 25 / 18, 851 / 648, 15661 / 11664]);
same([1, 2, 3, 4].map((i) => X.B[i]), [1 / 2, -1 / 8, 1 / 16, -5 / 128]), same([7 ** 3 * 5, 7 ** 4 * 13, 15661 + 15552], [1715, 31213, 31213]);
for (const n of range(0, 12)) { const h = X.home(n); ok(h.gap <= (7 / 9) ** (n + 1) && h.plus >= n + 1 && h.minus === 0); ok(X.B.slice(1, n + 1).reduce((s, b) => s + Math.abs(b), 0) <= 1); }
same([4, 5, 6, 7].map((n) => +X.home(n).value.toFixed(4)), [1.3284, 1.3362, 1.3316, 1.3344]);
for (const p of [3, 5, 7, 11, 13]) { const k = p < 7 ? 2 : 1, a = (p ** k + 1) / 2, b = (p ** k - 1) / 2, x = p ** k / b ** 2; ok(x < 1); near(1 + x, (a / b) ** 2); ok(b % p !== 0); }
// guessing
const nested = Math.SQRT2 + Math.sqrt(3); near(nested, 3.1462643699); near(nested ** 4 - 10 * nested ** 2 + 1, 0, 1e-9); near((3.146264 ** 2 - 5) ** 2, 23.99998, 1e-6);
same([4, 5, 9].map((d) => range(0, 2).map((w) => X.pass(w, d).length)), [[1, 1, 1], [1, 0, 1], [1, 0, 1]]);
same([0, 1, 2].map((w) => X.equation(X.pass(w, 4)[0])), ["3x^2+x-1 = 0", "8x^2+13x-2 = 0", "5x^2-11x+3 = 0"]); ok(X.HOW_MANY > 5000 && X.HOW_MANY < 9000);
for (const [d, x] of [(Math.sqrt(13) - 1) / 6, Math.PI - 3, (11 - Math.sqrt(61)) / 10].entries()) ok(X.SECRET[d] === x.toFixed(13).slice(2, 12));
for (const h of [1, 2, 3, 4, 5]) { const r = []; for (const a of range(1, h)) for (const b of range(-h, h)) for (const c of range(-h, h)) { const D = b * b - 4 * a * c; if (D > 0 && !Number.isInteger(Math.sqrt(D))) for (const s of [-1, 1]) { const x = (-b + s * Math.sqrt(D)) / (2 * a); if (x > 0 && x < 1) r.push(x); } } r.sort((x, y) => x - y); r.slice(1).forEach((x, i) => ok(x - r[i] < 1e-12 || x - r[i] >= 1 / (21 * h ** 4))); }
near(Math.cbrt(Math.sqrt(5) + 2) - Math.cbrt(Math.sqrt(5) - 2), 1); near(Math.exp(Math.PI) - Math.PI, 19.99909998, 1e-9);
{ const t = (k) => (4 / (8 * k + 1) - 2 / (8 * k + 4) - 1 / (8 * k + 5) - 1 / (8 * k + 6)) / 16 ** k; near(t(0), 3.13333333, 1e-8), near(t(0) + t(1), 3.141422, 1e-6), near(t(0) + t(1) + t(2), 3.141587, 1e-6), near(range(0, 11).reduce((s, k) => s + t(k), 0), Math.PI, 1e-12); }
for (const y of [0, 0.3, 0.8]) { near((16 * (4 - 2 * y ** 3 - y ** 4 - y ** 5)) / (16 - y ** 8), (16 * (1 - y)) / ((2 - y * y) * (y * y - 2 * y + 2))); near((16 * (1 - y)) / ((2 - y * y) * (y * y - 2 * y + 2)), (4 * y) / (y * y - 2) - (4 * y - 8) / (y * y - 2 * y + 2)); }
// four roots
for (const N of [5, 20, 60]) { const s = []; for (const a of range(1, N)) for (const b of range(a, N)) s.push(Math.sqrt(a) + Math.sqrt(b)); s.sort((x, y) => x - y); s.slice(1).forEach((x, i) => ok(x - s[i] < 1e-12 || x - s[i] >= 1 / (384 * N ** 3.5))); }
near(Math.sqrt(28) + Math.sqrt(82), 14.3468878, 1e-8), near(Math.sqrt(33) + Math.sqrt(74), 14.3468879, 1e-8);
// digits with signs: every pair of digits with every transfer, and the pairs of the piece
for (const a of range(-6, 6)) for (const b of range(-6, 6)) { const s = X.addSigned([a, 0], [b, 0]); const r = a + b - 10 * s.first; ok(Math.abs(s.first) <= 1 && Math.abs(r) <= 5); }
X.PAIRS.forEach(([x, y], i) => { for (const f of [x, y]) { const d = X.signed(f); ok(d.every((c) => Math.abs(c) <= 5)); near(d.reduce((s, c, j) => s + c / 10 ** (j + 1), 0), Number(f[0]) / Number(f[1]), 1e-8); } const v = Number(x[0]) / Number(x[1]) + Number(y[0]) / Number(y[1]), k = X.signedKnown(i, 9); near(k.reduce((s, c, j) => s + c / 10 ** j, 0), v, 1e-7); ok(k.every((c) => Math.abs(c) <= 6)); ok(v.toFixed(12).replace(".", "").startsWith(X.certain(i, 8)) || X.certain(i, 8) === "0"); });
// problems
for (const b of range(1, 60)) for (const a of range(0, b)) { for (const k of range(2, 9)) ok(!(k * a < (k - 1) * b && k * (a + 1) > (k - 1) * (b + 1))); }
for (const q of range(3, 9)) for (const p of range(1, q - 2)) if (X.gcd(p, q) === 1) ok(range(1, 80).some((b) => range(0, b - 1).some((a) => q * a < p * b && q * (a + 1) > p * (b + 1))), `${p}/${q}`);
same([7 * 142857, 7 * 142858, 4 ** 8, 10 * 3 ** 8], [999999, 1000006, 65536, 65610]); near(8 * (Math.log10(4) - Math.log10(3)), 0.99951, 1e-5); near(8 * 0.6021 - 8 * 0.4771, 1, 1e-12);
