// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual;

// the game: the rule against a search through all plays
{
  const win = new Map(), w = (a, b) => { if (a < b) [a, b] = [b, a]; const k = a * 200 + b; if (!win.has(k)) win.set(k, X.moves(a, b).some((n) => { const [c, d] = X.take(a, b, n); return X.over(c, d) || !w(c, d); })); return win.get(k); };
  for (let a = 1; a < 120; a++) for (let b = 1; b <= a; b++) {
    assert.equal(w(a, b), X.good(a, b));
    if (w(a, b)) { const [c, d] = X.take(a, b, X.reply(a, b)); assert(X.over(c, d) || !w(c, d)); }
    // the first quotient that is not 1
    let q = 1, k = 0, [c, d] = [a, b]; while (d && q === 1) { q = Math.floor(c / d); [c, d] = [d, c % d]; k++; }
    assert.equal(a === b || k % 2 === 1, w(a, b));
  }
  same(X.PAIRS.map((p) => X.good(...p)), [true, false, true, true, false]);
}

// the ropes
const run = (x, t) => [...t].reduce((y, c) => (c === "w" ? X.twist(y) : X.turn(y)), x);
same(run([0, 1], "wtwtwt"), [0, 1]);
same(run([5, 3], "twtwwwtww"), [0, 1]);
const untie = (x) => { let n = [0, 0]; while (x[0]) x[0] > 0 || !x[1] ? ((x = X.turn(x)), n[1]++) : ((x = X.twist(x)), n[0]++); return n; };
same(untie([4, 5]), [8, 4]);
for (let n = 2; n < 40; n++) same(untie([n - 1, n]), [2 * (n - 1), n - 1]);
// the numbers at the ends against the number, on words of chance; and the third move on paper
for (let k = 0; k < 400; k++) {
  let x = [0, 1], s = 7 - (k % 5), t = s + 1 + (k % 9), e = [s, s, t, t];
  for (let i = 0; i < 14; i++) { const c = Math.random() < 0.6; x = c ? X.twist(x) : X.turn(x); e = c ? X.twistEnds(e) : X.turnEnds(e); assert.equal(e[0] + e[3], e[1] + e[2]); same(X.ofEnds(e), x); same(run(x, "tt"), x); same(run(x, "wtwtwt"), x); }
}
for (const [u, v, w] of [[1, 5, 9], [-2, 7, 3]]) assert.equal(2 * w - (2 * v - u), 2 * (2 * w - v) - (2 * w - u));
// the picture that is drawn has the number that is said: follow the numbers along the lines
for (let p = -9; p < 10; p++) for (let q = 1; q < 8; q++) if (X.gcd(p, q) === 1) {
  const w = X.word([p, q]); let x = [w.at(-1), 1];
  for (const n of w.slice(0, -1).reverse()) { x = X.turn(x); x = X.tidy(x[0] + n * x[1], x[1]); }
  same(x, [p, q]);
  assert(w.every((n, i) => n === 0 && i === 0 || Math.sign(n) === (i % 2 ? -1 : 1) * Math.sign(p) || p === 0));
  assert.equal(X.lines([p, q]).filter((s) => !s.over).length, X.crossings([p, q]));
}
// two circles of words: with the twists r and f as matrices, turn = rfr = frf up to a sign
{
  const mul = ([a, b, c, d], [e, f, g, h]) => [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h], r = [1, 1, 0, 1], f = [1, 0, -1, 1], T = [0, -1, 1, 0], neg = (a) => a.map((v) => -v + 0), eq = (a, b) => assert(String(a.map((v) => v + 0)) === String(b.map((v) => v + 0)) || String(a.map((v) => v + 0)) === String(neg(b)));
  eq(mul(mul(r, f), r), T), eq(mul(mul(f, r), f), T), eq(mul(T, r), mul(f, T));
}

// even patterns: for all patterns up to 14 places, one up to a turn
for (let n = 1; n <= 14; n++) for (let k = 0; k <= n; k++) {
  const want = X.remainders(k, n), turns = new Set(want.map((_, i) => want.map((_, j) => +want[(i + j) % n]).join("")));
  let found = 0;
  for (let v = 0; v < 2 ** n; v++) { const p = Array.from({ length: n }, (_, j) => Boolean((v >> j) & 1)); if (p.filter(Boolean).length !== k || X.uneven(p)) continue; found++; assert(turns.has(p.map(Number).join(""))); }
  assert.equal(found, turns.size);
}
const at = (p) => p.flatMap((b, i) => (b ? [i] : []));
same(at(X.remainders(3, 8)), [0, 3, 6]);
same(at(X.remainders(7, 12)), [0, 2, 4, 6, 7, 9, 11]);
same(Array.from({ length: 12 }, (_, j) => (7 * j) % 12), [0, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5]);
const keys = Array.from({ length: 12 }, (_, j) => [0, 2, 4, 5, 7, 9, 11].includes(j));
assert.equal(X.uneven(keys), null), assert.equal(X.uneven(keys.map((v) => !v)), null);
same(Array.from({ length: 19 }, (_, i) => i + 1).filter((y) => (7 * y + 1) % 19 < 7), [3, 6, 8, 11, 14, 17, 19]);
{ const y = [3, 6, 8, 11, 14, 17, 19]; same(y.map((v, i) => (i < 6 ? y[i + 1] : 22) - v), [3, 2, 3, 3, 3, 2, 3]); }
{ const leap = (y) => y % 4 === 0 && (y % 100 !== 0 || y % 400 === 0), l = Array.from({ length: 401 }, (_, i) => 1600 + i).filter(leap); assert.equal(l.length - 1, 97); same([...new Set(l.slice(1).map((v, i) => v - l[i]))].sort(), [4, 8]); }
assert.equal(400, 4 * 97 + 12);

// bread
same(X.greedy([5n, 121n]).map((d) => String(d).length), [2, 3, 6, 12, 25]);
same(X.greedy([5n, 121n]).slice(0, 3), [25n, 757n, 763309n]);
same([33n, 121n, 363n].reduce(X.cut, [5n, 121n])[0], 0n);
same([3n, 15n].reduce(X.cut, [2n, 5n])[0], 0n);
{ let r = [3n, 1n]; for (let i = 1n; i <= 10n; i++) r = X.cut(r, i); same(r, [179n, 2520n]); same(X.greedy(r), [15n, 230n, 57960n]); }
for (let q = 2n; q < 60n; q++) for (let p = 1n; p < q; p++) { const g = X.greedy([p, q]); assert(g.length <= p && g.every((d, i) => !i || d > g[i - 1])); }
for (let q = 1; q < 50; q++) for (let p = 1; p < 30; p++) if (X.gcd(p, q) === 1) {
  const div = Array.from({ length: q }, (_, i) => i + 1).filter((d) => q % d === 0), rule = div.some((d) => div.some((e) => (d + e) % p === 0));
  let two = false; for (let a = 1; a <= (2 * q) / p; a++) { const n = p * a - q; if (n > 0 && (a * q) % n === 0) two = true; }
  assert.equal(rule, two);
}

// coins
const payable = (cs, top) => { const ok = [true]; for (let v = 1; v <= top; v++) ok[v] = cs.some((c) => c <= v && ok[v - c]); return ok; };
same(X.table(6, 9, 20), [0, 49, 20, 9, 40, 29]);
for (const s of [...X.SHOPS, [7, 15, 22], [4, 6, 9], [1, 3, 5], [10, 6, 15]]) {
  const w = X.table(...s), no = payable(s, 400).flatMap((v, i) => (v ? [] : [i]));
  assert.equal(no.length, w.reduce((t, v) => t + Math.floor(v / s[0]), 0)), assert.equal(no.length ? no.at(-1) : Math.min(-1, Math.max(...w) - s[0]), no.length ? Math.max(...w) - s[0] : Math.max(...w) - s[0]);
}
for (let a = 2; a < 14; a++) for (let k = 1; k < 16; k++) { const ok = payable(Array.from({ length: k + 1 }, (_, i) => a + i), 300), no = ok.lastIndexOf(false); assert.equal(no, Math.ceil((a - 1) / k) * a - 1); }

// resistors
{ let x = [1, 1]; for (let i = 0; i < 6; i++) x = X.tidy(x[0], x[0] + x[1]); for (let i = 0; i < 3; i++) x = X.tidy(x[0] + x[1], x[1]); same(x, [22, 7]); }
