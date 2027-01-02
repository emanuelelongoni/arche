// Tests by calculation of what the text says. Run: node check.mjs
import { strict as assert } from "node:assert";
import * as m from "./math.js";
const eq = assert.deepEqual, R = (n) => [...Array(n).keys()], near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);

// Forms: the text's examples, and on random forms that solve finds a filling from which every small filling comes.
const show = (t) => (t ? m.print(t) : null), [A, B, C, D] = m.PAIRS;
eq(show(m.solve(A.a, A.b)), "trip(via(harbour, y), back(via(harbour, y)))");
eq([B, C].map((p) => m.solve(p.a, p.b)), [null, null]);
const t = (a, b) => ["trip", a, b], H = ["harbour"], K = ["castle"], bk = (a) => ["back", a];
eq(m.solve(t("x", "x"), t(H, K)), null); eq(m.solve(t("x", bk("x")), t("y", "y")), null); eq(show(m.solve(t("x", "y"), t("z", bk("z")))), "trip(z, back(z))");
eq(show(m.solve(D.a, D.b)).match(/u/g).length, 14);
eq(show(m.common(t(H, bk(H)), t(K, bk(K)))), "trip(v0, back(v0))");
let seed = 5; const rnd = (n) => ((seed = (seed * 48271) % 2147483647), seed % n);
const rand = (d, L) => (d === 0 || rnd(3) === 0 ? (rnd(2) ? L[rnd(L.length)] : [["h"], ["k"]][rnd(2)]) : rnd(2) ? ["b", rand(d - 1, L)] : ["t", rand(d - 1, L), rand(d - 1, L)]);
const fits = (g, s, f = {}) => (m.isLetter(g) ? (f[g] === undefined ? ((f[g] = s), true) : m.same(f[g], s)) : !m.isLetter(s) && g[0] === s[0] && g.length === s.length && g.slice(1).every((u, i) => fits(u, s[i + 1], f)));
const closed = [["h"], ["k"]]; for (const a of [...closed]) closed.push(["b", a]); for (const a of closed.slice(0, 4)) for (const b of closed.slice(0, 4)) closed.push(["t", a, b]);
const fill = (g, f) => (m.isLetter(g) ? f[g] : [g[0], ...g.slice(1).map((u) => fill(u, f))]);
let solved = 0;
for (let i = 0; i < 3000; i++) {
  const a = rand(2, ["x", "y"]), b = rand(2, ["z", "w"]), s = m.solve(a, b);
  const fa = new Set(), all = [];
  for (const p of closed) for (const q of closed) { fa.add(show(fill(a, { x: p, y: q }))); all.push(fill(b, { z: p, w: q })); }
  const both = all.filter((v) => fa.has(show(v)));
  if (s) { solved++; assert(fits(a, s) && fits(b, s)); for (const v of both) assert(fits(s, v)); } else eq(both.length, 0);
  const c = m.common(a, b); assert(fits(c, a) && fits(c, b));
}
assert(solved > 500);
// Words and rulers.
const words = (n) => (n ? words(n - 1).flatMap((w) => ["a", "b", "c"].map((c) => w + c)) : [""]), both = [3, 4, 5].flatMap(words).filter((w) => w.includes("abc") && w.includes("cab"));
eq(both.filter((w) => w.length <= 4), ["cabc"]); assert(both.includes("abcab") && !"abcab".includes("cabc"));
eq([1, 2, 3, 4, 6, 8].filter((r) => 24 % r === 0 && 36 % r === 0), [1, 2, 3, 4, 6]);
// Lists.
eq(m.join([0, 0, 1], [0, 0, 1, 2]).length, 5);
for (let i = 0; i < 300; i++) { const k = 1 + rnd(4), p = R(1 + rnd(9)).map(() => rnd(k)); assert(m.join(p, p).length * k >= p.length ** 2); }
// Averages.
const num = (f, p) => { const [l, u] = m.bounds(m.cut(f, p, 13)); assert(l <= u); return (l + u) / 2; };
for (const p of [0, 0.2, 0.5, 0.7, 1]) { near(num((x) => x, p), p, 1e-3); near(num((x) => x * x, p), (2 * p * p + p) / 3, 1e-3); }
// Creases: really folded, by the rule, and by the mirror.
eq(["D", "DDU", "DDUDDUU"], [1, 2, 3].map(m.fold));
for (const n of R(9).slice(1)) eq(m.fold(n), R(2 ** n - 1).map((i) => m.crease(i + 1)).join(""));
for (const n of R(9)) for (let j = 1; j < 2 ** n; j++) assert(m.crease(2 ** n + j) !== m.crease(2 ** n - j));
eq([m.crease(100), m.crease(2048)], ["D", "D"]);
for (const n of R(13)) near(Math.hypot(...m.strip(n, 90).at(-1)), Math.sqrt(2 ** n), 1e-6);
const tm = [null, "D"]; for (let k = 2; k < 8; k++) tm[k] = k % 2 ? (tm[(k - 1) / 2] === "D" ? "U" : "D") : tm[k / 2];
eq(tm.slice(1).join(""), "DDUDUUD");
// Networks: wishes in the rule with digits, back and forth, and small networks that fulfil small wishes.
for (let w = 0; w < 3 ** 6; w++) { const d = R(6).map((i) => Math.floor(w / 3 ** i) % 3), b = 2 ** 6 + d.reduce((s, v, i) => s + (v === 1 ? 2 ** i : 0), 0); R(6).forEach((i) => d[i] && eq(m.digits(i, b), d[i] === 1)); }
for (const order of R(64)) {
  const pairs = [], L = m.tossed(3), T = m.tossed(7);
  for (const i of R(8)) { const s = (order >> (i % 6)) & 1; pairs.push(m.partner(s ? T : L, s ? L : T, pairs, s)); }
  for (const p of pairs) for (const q of pairs) eq(L(p[0], q[0]), T(p[1], q[1]));
  eq(new Set(pairs.map((p) => p[0])).size, 8); eq(new Set(pairs.map((p) => p[1])).size, 8);
}
const kind = (n, j, k) => { const go = (i, c) => (c.length === k ? R(2 ** k).every((s) => R(n).some((v) => !c.includes(v) && c.every((x, t) => j(v, x) === !!((s >> t) & 1)))) : R(n).slice(i).every((x) => go(x + 1, [...c, x]))); return go(0, []); };
assert(kind(4, (a, b) => Math.abs(a - b) === 2, 1));
for (const n of [1, 2, 3]) for (let g = 0; g < 2 ** ((n * (n - 1)) / 2); g++) { const e = new Set(); let i = 0; for (const a of R(n)) for (const b of R(a)) if ((g >> i++) & 1) e.add(`${a} ${b}`).add(`${b} ${a}`); assert(!kind(n, (a, b) => e.has(`${a} ${b}`), 1)); }
assert(kind(9, (a, b) => a !== b && ((a % 3 === b % 3) !== (Math.floor(a / 3) === Math.floor(b / 3))), 2));
// Round the table.
for (const n of [3, 4, 5]) for (let d = 0; d < 2 ** n; d++) eq(R(2 ** n).some((c) => R(n).every((i) => (((c >> i) ^ (c >> ((i + 1) % n))) & 1) === ((d >> i) & 1))), R(n).filter((i) => (d >> i) & 1).length % 2 === 0);
// Tops: for all orders on three points and maps to the parts of a set with two elements.
const P3 = R(8).map((g) => (a, b) => a === b || (a === 0 && b === 1 && !!(g & 1)) || (a === 1 && b === 2 && !!(g & 2)) || (a === 0 && b === 2 && !!(g & 4))).filter((l) => !(l(0, 1) && l(1, 2)) || l(0, 2));
for (const le of P3) {
  const down = R(8).filter((s) => R(3).every((b) => !((s >> b) & 1) || R(3).every((a) => !le(a, b) || (s >> a) & 1))), D = (p) => R(3).reduce((s, a) => s | (le(a, p) ? 1 << a : 0), 0);
  for (const f of R(64).map((c) => [c & 3, (c >> 2) & 3, c >> 4]).filter((f) => R(3).every((a) => R(3).every((b) => !le(a, b) || (f[a] & ~f[b]) === 0)))) {
    const fixed = new Map([[0, 0], ...R(3).map((p) => [D(p), f[p]])]), free = down.filter((d) => !fixed.has(d));
    let n = 0;
    for (let c = 0; c < 4 ** free.length; c++) { const F = Object.fromEntries([...fixed, ...free.map((d, i) => [d, Math.floor(c / 4 ** i) % 4])]); if (down.every((x) => down.every((y) => F[x | y] === (F[x] | F[y])))) n++; }
    eq(n, 1);
  }
}
// Bold play: exact rule against the series of games.
const Q = (t, w, n = 50) => (t <= 0 ? 0 : t >= 1 ? 1 : n === 0 ? 0 : t <= 0.5 ? w * Q(2 * t, w, n - 1) : w + (1 - w) * Q(2 * t - 1, w, n - 1));
for (const t of [0.25, 0.75, 1 / 3, 0.6]) near(Q(t, 0.5), t); near(Q(0.75, 0.3), 0.3 + 0.7 * 0.3);
console.log("uniqueness: all right");
