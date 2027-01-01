// Tests by numbers of what the text and the pieces of "The closed box" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i), same = (a, b, m) => assert.deepEqual(a, b, m), near = (a, b, e = 1e-6, m) => assert(Math.abs(a - b) < e * Math.max(1, Math.abs(a)), `${m ?? ""} ${a} ${b}`);
const S = { 4: X.perms(4), 5: X.perms(5) }, id = (n) => range(n);

// ---- the button
same(X.boxes.map((g) => g.length), [6, 12, 8, 4, 24, 4, 3]);
assert.equal(X.closure([[1, 2, 3, 0], [2, 1, 0, 3]], 4).length, 8);
same(X.after([1, 2, 0], [0, 2, 1]), [1, 0, 2]); // first the exchange of 1 and 2, then the round
// all groups of shuffles of four places; chains that begin with the one that moves nothing
const subgroups = new Map();
for (const a of S[4]) for (const b of S[4]) { const g = X.closure([a, b], 4); subgroups.set(g.map((p) => p.join("")).sort().join(), g); }
assert.equal(subgroups.size, 30);
for (const G of subgroups.values()) for (const H of subgroups.values()) if (H.length < G.length && H.every((h) => G.some((g) => g.join() === h.join()))) assert(2 * H.length <= G.length);
near(range(40).reduce((s, k) => s + 0.5 ** (10 * (k + 1)), 0), 1 / 1023);
{ // the rule with k presses, by a finite recurrence in floating point: the chance to stop too early, for every box with four cups
  const L = [...subgroups.values()], key = (g) => g.map((p) => p.join("")).sort().join(), join = (H, g) => key(X.closure([...H, g], 4));
  for (const k of [2, 3, 10]) for (const G of L) {
    const memo = {}, fail = (h) => { const H = subgroups.get(h); if (H.length === G.length) return 0; return (memo[h] ??= (() => { const q = H.length / G.length; let out = 0; for (const g of G.filter((x) => !H.some((y) => y.join() === x.join()))) out += fail(join(H, g)); return q ** k + ((1 - q ** k) * out) / (G.length - H.length); })()); };
    assert(fail("0123") <= 1 / (2 ** k - 1) + 1e-12, `${k} ${G.length}`);
  }
}
assert.equal(X.saysOpen(new Map([["a", [1, 2, 3, 0]]]), X.boxes[3]), "The list has 4 entries. You have seen 1. The others follow from these.");

// ---- drawings
const arrows = S[4].length && range(4).flatMap((i) => range(4).filter((j) => j !== i).map((j) => [i, j])), sizes = new Set();
for (const m of range(4096)) { const d = arrows.filter((_, k) => (m >> k) & 1), g = X.kept(d); sizes.add(g.length); if (m % 37 === 0) assert.equal(X.closure(g, 4).length, g.length); }
same([...sizes].sort((a, b) => a - b), [1, 2, 3, 4, 6, 8, 24]);
const A4 = S[4].filter(X.even);
assert.equal(A4.length, 12);
for (const [i, j] of arrows) for (const [k, l] of arrows) { const c = S[4].filter((p) => p[i] === k && p[j] === l); assert(c.length === 2 && c.filter(X.even).length === 1); }
for (const G of subgroups.values()) { const lists = new Set(G.map((p) => p.join())); assert.equal(S[4].filter((t) => [...G].every((p) => lists.has(X.after(t, p).join()))).length, G.length); }
const square = [[0, 1], [1, 2], [2, 3], [3, 0]];
assert.equal(X.kept(square).length, 4), assert.equal(X.kept([...square, ...square.map(([i, j]) => [j, i])]).length, 8);

// ---- numbers without names
{ const [a, b] = [3 + Math.SQRT2, 3 - Math.SQRT2]; near(a + b, 6), near(a * b, 7), near(a * a + b * b, 22), near(a - b, Math.sqrt(8)); }
{
  const [a, b, c] = X.realRoots([1, 0, -4, 1]), P = a * a * b + b * b * c + c * c * a, Q = a * b * b + b * c * c + c * a * a;
  near(P + Q, 3), near(P * Q, -55), same([P, Q].map((x) => Math.min(Math.abs(x - (3 + Math.sqrt(229)) / 2), Math.abs(x - (3 - Math.sqrt(229)) / 2)) < 1e-6), [true, true]);
  for (const [u, v, w] of [[1, 2, 5], [-3, 4, 7]]) { const s = u + v + w, t = u * v + v * w + w * u, e = u * v * w; assert.equal((u * u * v + v * v * w + w * w * u) * (u * v * v + v * w * w + w * u * u), s ** 3 * e + t ** 3 - 6 * s * t * e + 9 * e * e); }
}
const q = X.quartics[0], r = X.rootsOf(q);
same(r.map((x) => x.toFixed(3)), ["-2.924", "-0.737", "1.510", "2.151"]);
same(X.splitValues(q).map((x) => +x.toFixed(6)), [-7 - Math.sqrt(41), -2, -7 + Math.sqrt(41)].map((x) => +x.toFixed(6)));
for (const Q of X.quartics) for (const s of X.splitValues(Q)) {
  const w = X.rootsOf(Q), [[a, b], [c, d]] = X.pairing(Q, s);
  near((w[a] + w[b]) ** 2, -s), near((w[c] + w[d]) ** 2, -s);
  const [m, n] = X.lineThrough(w[a], w[b]), [m2, n2] = X.lineThrough(w[c], w[d]);
  for (const x of [-2, 0.3, 1.7]) for (const y of [-1, 4]) near((y - m * x - n) * (y - m2 * x - n2), X.curve(Q, s)(x, y));
  for (const x of w) near(X.curve(Q, 1.234)(x, x * x), 0, 1e-6);
}
for (const [x, y] of [[0, 0], [1, 5], [-2, 3]]) near(X.curve(q, -2)(x, y), (y - 3) ** 2 - 2 * (x - 1) ** 2);
near((Math.SQRT2 + Math.sqrt(14 - 4 * Math.SQRT2)) / 2, r[3]), near((Math.SQRT2 - Math.sqrt(14 - 4 * Math.SQRT2)) / 2, r[1]), near((-Math.SQRT2 + Math.sqrt(14 + 4 * Math.SQRT2)) / 2, r[2]), near((-Math.SQRT2 - Math.sqrt(14 + 4 * Math.SQRT2)) / 2, r[0]);
for (const t of [-4, -2, -1, 1, 2, 4]) assert(t ** 3 + 14 * t ** 2 + 45 * t + 4 !== 0); // no whole splitting value for the second one
assert(range(201).map((i) => +((i - 160) / 10).toFixed(1)).filter((t) => X.caught(q, t) !== undefined).length === 3, "the slider meets each splitting value once");

// ---- the number that knows them all
for (const e of X.known) {
  const T = X.table(e), n = T.roots.length;
  assert.equal(T.list.length, n === 3 ? 6 : 24), assert.equal(T.list.filter((v) => v.factor === 0).length, e.box.length);
  // the product over one class has whole coefficients, and over a part of it not (for each way to split a class in two, the part with the first value is tested): so the classes are the irreducible factors
  const poly = (l) => l.reduce((f, v) => { const g = Array(f.length + 1).fill(0); f.forEach((c, i) => ((g[i] += c), (g[i + 1] -= c * v))); return g; }, [1]), whole = (f) => f.every((c) => Math.abs(c - Math.round(c)) < 1e-3);
  const classes = [...new Set(T.list.map((v) => v.factor))].map((k) => T.list.filter((v) => v.factor === k).map((v) => v.V));
  for (const c of classes) { assert(whole(poly(c)), e.name); for (const m of range(2 ** c.length - 1).slice(1)) if (m & 1) assert(!whole(poly(c.filter((_, i) => (m >> i) & 1))), `${e.name} splits further`); }
  for (const v of T.list) { const row = X.formulas(e, T, v.V); if (v.factor === 0) row.forEach((x, i) => near(x, T.roots[v.p[i]], 1e-5)); else assert(row.some((x) => T.roots.every((y) => Math.abs(x - y) > 1e-2))); }
}
{
  const T = X.table(X.known[0]);
  for (const v of T.list.filter((w) => w.factor === 0)) near(v.V ** 3 - 9 * v.V - 9, 0, 1e-6, "m"), [2 + v.V - v.V ** 2 / 3, 2 - v.V ** 2 / 3, -4 - v.V + (2 * v.V ** 2) / 3].forEach((x, i) => near(x, T.roots[v.p[i]], 1e-6));
  for (const v of T.list.filter((w) => w.factor)) near(v.V ** 3 - 9 * v.V + 9, 0);
}

// ---- clocks
const quintic = [1, 0, 0, 0, -4, 2], prod = (f, g) => { const h = Array(f.length + g.length - 1).fill(0); f.forEach((a, i) => g.forEach((b, j) => (h[i + j] += a * b))); return h; }, m7 = (f) => f.map((c) => ((c % 7) + 7) % 7);
same(m7(prod([1, 4, 6], [1, 3, 3, 5])), m7(quintic)), same(X.degrees(quintic, 7), [2, 3]), same(X.degrees(quintic, 3), [5]), assert.equal(X.degrees(quintic, 2), undefined);
const tally = (f, N) => { const t = {}; for (const p of X.primes.filter((p) => p < N)) { const d = X.degrees(f, p); if (d) t[d] = (t[d] ?? 0) + 1; } return t; };
{ const t = tally([1, 0, -3, 1], 550); same(Object.keys(t).sort(), ["1,1,1", "3"]); assert(t["1,1,1"] > 25 && t["1,1,1"] < 40 && t[3] > 60); }
for (const [f, G] of [[X.clocks[1].f, X.boxes[2]], [quintic, S[5]], [X.clocks[3].f, S[5].filter((p) => X.starTo(0, p) === 0 && X.even(p))]]) {
  const t = tally(f, 4000), total = Object.values(t).reduce((a, b) => a + b), want = {};
  for (const p of G) want[X.pattern(p)] = (want[X.pattern(p)] ?? 0) + 1 / G.length;
  same(Object.keys(t).sort(), Object.keys(want).sort());
  for (const k in want) assert(Math.abs(t[k] / total - want[k]) < 0.05, `${k} ${t[k] / total} ${want[k]}`);
}
for (const G of subgroups.values()) { const kinds = new Set(range(4).map((i) => [...new Set(G.map((p) => p[i]))].sort().join())).size; assert.equal(G.reduce((s, p) => s + p.filter((x, i) => x === i).length, 0), kinds * G.length); }

// the proof with letters: coefficients at random whole numbers instead of letters, m and k whole, and m the same if the box permutes them
{
  const w = X.realRoots([1, 0, -8, 4, 7], -5, 5), G = X.known[2].box, V = (u, p) => u.reduce((s, c, i) => s + c * w[p[i]], 0), at = (u, y, l) => l.reduce((s, p) => s * (y - V(u, p)), 1), rest = S[4].filter((p) => !G.some((g) => g.join() === p.join()));
  for (const u of [[1, 2, 3, 5], [0, 1, 4, -1], [2, -1, 1, 3]]) for (const y of [0, 1, -2]) { const m = at(u, y, G); for (const v of [m, at(u, y, rest)]) assert(Math.abs(v - Math.round(v)) < 0.02, `${u} ${y} ${v}`); for (const t of G) near(at(range(4).map((i) => u[t[i]]), y, G), m, 1e-6); }
  assert(rest.some((t) => Math.abs(at(range(4).map((i) => [1, 2, 3, 5][t[i]]), 1, G) - at([1, 2, 3, 5], 1, G)) > 1));
}
same(X.realRoots(quintic).length, 3), same([-2, 0, 1, 2].map((x) => x ** 5 - 4 * x + 2), [-22, 2, -1, 26]);
same(X.degrees([1, 0, -8, 4, 7], 3), [4]), same(X.degrees([1, 0, -8, 4, 7], 7), [1, 1, 2]);
for (const p of X.primes.slice(0, 200)) { const d = X.degrees([1, 0, 0, 0, 1], p); assert(p === 2 ? !d : d.length > 1); }

// ---- six stars
assert.equal(X.stars.length, 6), assert.equal(new Set(X.stars.map((s) => s.key)).size, 6);
const affine = [1, 2, 3, 4].flatMap((u) => range(5).map((w) => range(5).map((i) => (u * i + w) % 5))), first = X.stars.findIndex((s) => s.c.join("") === "01234");
for (const k of range(6)) assert.equal(S[5].filter((p) => X.starTo(k, p) === k).length, 20);
same(S[5].filter((p) => X.starTo(first, p) === first).map((p) => p.join("")).sort(), affine.map((p) => p.join("")).sort());
for (const p of affine) assert.equal(X.even(p), [1, 4].includes((p[1] - p[0] + 5) % 5));
for (const p of S[5].filter((p) => X.pattern(p).join() === "5")) assert.equal(X.pattern(range(6).map((k) => X.starTo(k, p))).join(), "1,5");
same(X.pattern(X.after([1, 2, 3, 4, 0], [1, 4, 0, 2, 3])), [1, 1, 3]), same(X.after([1, 2, 3, 4, 0], [1, 4, 0, 2, 3]), [2, 0, 1, 3, 4]);
for (const p of S[5].filter((p) => X.pattern(p).join() === "1,1,1,2")) assert.equal(X.pattern(range(6).map((k) => X.starTo(k, p))).join(), "2,2,2");
assert.equal(X.closure(S[5].filter((p) => X.pattern(p).join() === "5"), 5).length, 60);
// three equations fix the equation of the six stars: the square for x^5 - 5x + 4, with whole numbers
{ const h = [1, -20, 300, -4000], q2 = prod([1, -10], [1, -10]), left = prod(prod(q2, q2), [1, 0, 400]); left[5] += 256 * -3125, left[6] += 256 * -9375 * -5; same(prod(h, h), left); }
for (const [f, want] of [[[1, 0, 0, 0, -1, 0], [[-0, -4], [0, 4], [2, 0], [2, 0], [2, 0], [2, 0]]], [[1, 0, 0, 0, 0, -1], [0, 1, 2, 3, 4].map((j) => [5 * Math.cos((2 * Math.PI * j) / 5), 5 * Math.sin((2 * Math.PI * j) / 5)]).concat([[0, 0]])]]) {
  const got = starValues(f); for (const w of want) { const k = got.findIndex((g) => Math.hypot(g[0] - w[0], g[1] - w[1]) < 1e-6); assert(k >= 0, `${f} ${w}`), got.splice(k, 1); }
}
// the discriminant with fractions: (4a)^5 f(-5b/4a) = -b(256a^5 + 3125b^4)
for (const [a, b] of [[3, 2], [-5, 12], [7, -1]]) assert.equal((-5 * b) ** 5 + a * (-5 * b) * (4 * a) ** 4 + b * (4 * a) ** 5, -b * X.delta2(a, b));
// the equation of the six stars, with complex roots
function starValues(f) { const { z, mul } = complexRoots(f), add = (u, v) => [u[0] + v[0], u[1] + v[1]]; return X.stars.map(({ c }) => range(5).reduce((s, i) => add(s, mul(mul(z[c[i]], z[c[i]]), add(mul(z[c[(i + 1) % 5]], z[c[(i + 4) % 5]]), mul(z[c[(i + 2) % 5]], z[c[(i + 3) % 5]])))), [0, 0])); }
function complexRoots(f) {
  let z = range(f.length - 1).map((k) => { const t = 0.4 + (2 * Math.PI * k) / (f.length - 1); return [2 * Math.cos(t), 2 * Math.sin(t)]; });
  const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], sub = ([a, b], [c, d]) => [a - c, b - d], div = (u, [c, d]) => { const n = c * c + d * d; return mul(u, [c / n, -d / n]); };
  for (let k = 0; k < 500; k++) z = z.map((x, i) => sub(x, div(f.reduce((s, c) => { const t = mul(s, x); return [t[0] + c, t[1]]; }, [0, 0]), z.reduce((m, y, j) => (i === j ? m : mul(m, sub(x, y))), [1, 0]))));
  return { z, mul };
}
for (const y of range(13)) assert(((y - 110) ** 4 * (y * y + 16 * 3025) % 13 - (3125 * 88 ** 4 % 13) * (y - 165)) % 13 !== 0);
for (const [a, b] of [[15, 12], [-5, 12], [-55, 88], [20, 16], [-4, 2], [3, -7], [-1, 1], [0, 2]]) {
  const { z, mul } = complexRoots([1, 0, 0, 0, a, b]), add = (u, v) => [u[0] + v[0], u[1] + v[1]];
  const values = X.stars.map(({ c }) => range(5).reduce((s, i) => add(s, mul(mul(z[c[i]], z[c[i]]), add(mul(z[c[(i + 1) % 5]], z[c[(i + 4) % 5]]), mul(z[c[(i + 2) % 5]], z[c[(i + 3) % 5]])))), [0, 0]));
  for (const y of [1, -2, 7.5]) { const p = values.reduce((m, v) => mul(m, [y - v[0], -v[1]]), [1, 0]); near(p[0], (y + 2 * a) ** 4 * (y * y + 16 * a * a) - 3125 * b ** 4 * (y + 3 * a), 1e-6), assert(Math.abs(p[1]) < 1e-3 * Math.max(1, Math.abs(p[0]))); }
  let d = [1, 0]; for (const i of range(5)) for (const j of range(i)) { const w = [z[i][0] - z[j][0], z[i][1] - z[j][1]]; d = mul(d, mul(w, w)); }
  near(d[0], X.delta2(a, b));
}
assert(30 ** 4 * 16 * 225 === 2916000000 && 3125 * 12 ** 4 * 45 === 2916000000 && 4 * 30 ** 3 * 16 * 225 === 388800000 && 3125 * 12 ** 4 === 64800000);
assert(X.delta2(-5, 12) === 8000 ** 2 && X.delta2(-55, 88) === 242000 ** 2 && -5 * 5 ** 4 * 256 === -800000 && 256 * 55 ** 5 === 128840800000 && 3125 * 88 ** 4 === 187404800000);
{ const F = (y) => (y - 10) ** 4 * (y * y + 400) - 3125 * 12 ** 4 * (y - 15); assert(F(40) === 0 && F(40.001) * F(39.999) < 0); }
same(X.degrees([1, 0, 0, 0, -5, 12], 3), [1, 2, 2]);
same([X.size(15, 12), X.size(-5, 12), X.size(20, 16), X.size(-4, 2), X.size(-55, 88), X.size(11, 44)], [20, 10, 60, 120, 60, 10]);

// ---- the map: how many of each kind; for the dark squares with a not 0 no prime shows a pattern that the box does not have
{
  const l = X.rare(), n = (k) => l.filter((v) => v[2] === k).length;
  same([n(0), n(20), n(10), n(60)], [246, 101, 3, 2]);
  for (const [a, b, k] of l) if (k && k !== 60) { const y = X.starValue(a, b); assert(4 * (y + 2 * a) ** 3 * (y * y + 16 * a * a) + 2 * y * (y + 2 * a) ** 4 !== 3125 * b ** 4, `${a} ${b} simple`); }
  assert.equal(l.filter((v) => v[2] && v[0]).length, 8);
  const groups = { 20: affine, 10: affine.filter(X.even), 60: S[5].filter(X.even) }, pats = Object.fromEntries(Object.entries(groups).map(([k, G]) => [k, new Set(G.map((p) => X.pattern(p).join()))]));
  for (const [a, b, k] of l) if (k && a) { const seen = Object.keys(tally([1, 0, 0, 0, a, b], 500)); assert(seen.every((s) => pats[k].has(s)), `${a} ${b}`); }
}

// ---- in the dark
const Apoly = prod(prod([1, 0, -2], [1, 0, -3]), [1, 0, -6]), Bpoly = prod(prod([1, 0], [1, -1]), [1, 0, -10, 0, 1]);
for (const p of X.primes.filter((p) => p > 3 && p < 1000)) same(X.degrees(Apoly, p), X.degrees(Bpoly, p));
same(X.degrees(Apoly, 5), [1, 1, 2, 2]), same(X.degrees(Apoly, 7), [1, 1, 2, 2]);
{ let f = 1n; for (let i = 2n; i <= 23n; i++) f *= i; assert(f % 10200960n === 0n && f / 10200960n === 2534272925184000n); }
{ const p = 411000011; assert(10108 * Math.sqrt(p) + 14686 < 205e6 && p - 2 - 10110 * Math.sqrt(p) - 14683 > 205e6 && Math.abs(411207463 - (p - 2)) < 10110 * Math.sqrt(p)); assert(!range(20300).some((k) => k > 1 && p % k === 0)); }

// ---- the four problems
const eleven = [1, 1, -4, -3, 3, 1];
same([2, 3, 5, 7].map((p) => X.degrees(eleven, p).join()), ["5", "5", "5", "5"]), same(X.degrees(eleven, 23), [1, 1, 1, 1, 1]);
for (const p of X.primes.slice(0, 100)) { const d = X.degrees(eleven, p); assert(d ? ["5", "1,1,1,1,1"].includes(d.join()) : p === 11); }
{ let a = 2 * Math.cos((2 * Math.PI) / 11); const l = []; for (const _ of range(5)) near(eleven.reduce((s, c) => s * a + c, 0), 0), l.push(a), (a = a * a - 2); near(a, l[0]), assert.equal(new Set(l.map((x) => x.toFixed(6))).size, 5); }
{ const c = {}; for (const p of affine) c[X.pattern(p)] = (c[X.pattern(p)] ?? 0) + 1; same(c, { 5: 4, "1,4": 10, "1,2,2": 5, "1,1,1,1,1": 1 }); }
{ const f = [1, 0, -7, 3, 1]; same(X.degrees(f, 2), [1, 3]), same(X.degrees(f, 11), [2, 2]); const w = X.realRoots(f); let d = 1; for (const i of range(4)) for (const j of range(i)) d *= (w[i] - w[j]) ** 2; near(d, 33489), assert.equal(183 ** 2, 33489); }
