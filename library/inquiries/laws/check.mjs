// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const R = (n) => Array.from({ length: n }, (_, i) => i), eq = assert.equal, same = assert.deepEqual;

// the word in the middle
{ const c = X.cases(X.words()); eq(c.right, 64); }
const tables = function* (n) { for (let v = 0; v < n ** (n * n); v++) yield R(n).map((i) => R(n).map((j) => Math.floor(v / n ** (n * i + j)) % n)); };
eq(Math.max(...[...tables(3)].map((T) => X.cases(T).right)), 24);
eq(Math.max(...[...tables(2)].map((T) => X.cases(T).right)) < 8, true);
{
  const found = [], T = X.blank(4);
  const go = (k) => {
    if (X.cases(T).bad.length) return;
    if (k === 16) return void found.push(JSON.stringify(T));
    for (let v = 0; v < 4; v++) (T[k >> 2][k & 3] = v), go(k + 1);
    T[k >> 2][k & 3] = null;
  };
  go(0);
  eq(found.length, 12);
  const names = new Set(), W = X.words();
  const perms = (l) => (l.length ? l.flatMap((a) => perms(l.filter((b) => b !== a)).map((p) => [a, ...p])) : [[]]);
  for (const p of perms(R(4))) { const V = X.blank(4); for (const i of R(4)) for (const j of R(4)) V[p[i]][p[j]] = p[W[i][j]]; names.add(JSON.stringify(V)); }
  same([...names].sort(), found.sort());
  for (const f of found) eq(R(4).filter((i) => JSON.parse(f)[i][i] === i).length, 2);
}
for (const k of [1, 2, 3, 4]) { const D = R(k * k).map((i) => [Math.floor(i / k), i % k]), m = (x, y) => x[1] * k + y[0]; for (const x of D) for (const y of D) for (const z of D) eq(m(D[m(x, y)], D[m(y, z)]), y[0] * k + y[1]); }

// companies
for (let n = 1; n < 200; n++) eq(n % 2 === 1 && (n * (n - 1)) % 6 === 0, n % 6 === 1 || n % 6 === 3);
const seven = ["123", "145", "167", "246", "257", "347", "356"].map((g) => [...g].map((v) => v - 1));
const nine = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6]];
for (const [n, g] of [[7, seven], [9, nine]]) { eq(new Set(g.flatMap(X.pairsOf)).size, (n * (n - 1)) / 2); assert(X.thirdsSay(n, g, []).startsWith("All")); }
{ const m = (a, b) => (a === b ? a : seven.find((g) => g.includes(a) && g.includes(b)).find((v) => v !== a && v !== b)); for (const a of R(7)) for (const b of R(7)) eq(m(a, m(a, b)), b), eq(m(a, b), m(b, a)); eq(m(3, m(0, 1)), 6), eq(m(m(3, 0), m(3, 1)), 2); }

// x(yx) = y
{
  const ends = (T) => R(T.length).every((x) => R(T.length).every((y) => T[x][T[y][x]] === y)), sym = (T) => T.every((r, i) => r.every((v, j) => v === T[j][i])), mirror = (T) => R(T.length).every((x) => R(T.length).every((y) => T[T[x][y]][x] === y));
  for (const n of [1, 2, 3]) for (const T of tables(n)) if (ends(T)) assert(sym(T) && mirror(T)); else assert(!mirror(T));
  const T = [[0, 2, 3, 1], [3, 1, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3]];
  assert(ends(T) && mirror(T) && !sym(T));
  // the corners turn: each row is a turn about its own corner, always in the same sense
  const P = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], det = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
  same([...new Set(R(4).flatMap((x) => R(4).filter((y) => y !== x).map((y) => Math.sign(det(P[x], P[y], P[T[x][y]])))))].length, 1);
}
// the piece: two steps are enough, one is not
{
  const next = (t) => X.parts(t).flatMap((w) => { const v = X.get(t, w), s = X.shorter(v); return [...(s ? [X.put(t, w, s)] : []), ...["x", "y", ["x", "y"]].filter((u) => X.size(t) + 2 * X.size(u) <= X.MOST).map((u) => X.put(t, w, X.longer(v, u)))]; });
  const one = next(X.START), two = one.flatMap(next);
  assert(!one.some((t) => X.same(t, X.GOAL)) && two.some((t) => X.same(t, X.GOAL)));
}

// the law that needs infinity: finite tables, and the infinite one
{
  const law = (T, n) => R(n).every((x) => R(n).every((y) => R(n).every((z) => T[T[T[T[y][y]][y]][x]][T[T[y][y]][z]] === x)));
  for (const n of [2, 3]) for (const T of tables(n)) assert(!law(T, n));
  // numbers as 1, small numbers, and signs for 2^k and 3^k where they are too large
  const two = (k) => (typeof k === "number" && k < 40 ? 2 ** k : `2^${k}`), three = (k) => (typeof k === "number" && k < 25 ? 3 ** k : `3^${k}`);
  const log3 = (x) => { if (typeof x === "string") { if (!x.startsWith("3^")) return 0; const k = x.slice(2); return isNaN(k) ? k : +k; } let k = 0; while (x % 3 === 0) (x /= 3), k++; return x === 1 ? k : 0; };
  const op = (x, y) => (x === y ? two(x) : x === 1 ? three(y) : log3(x) || 1);
  for (let y = 1; y < 60; y++) { const b = op(y, y), c = op(b, y); eq(c, 1); for (let x = 1; x < 60; x++) for (const z of [...R(60).slice(1), b, op(b, b)]) assert.equal(op(op(c, x), op(b, z)), x); }
}

// ropes
const [clover, shadow, eight] = X.ROPES.map((r) => X.drawing(r));
same([clover, shadow, eight].map((d) => d.crossings.length), [3, 3, 4]);
same([clover, shadow, eight].map((d) => [X.colourings(d, 3), X.colourings(d, 5)]), [[9, 5], [3, 5], [3, 25]]);
for (const c of clover.crossings) eq(new Set([c.over, ...c.low]).size, 3);
for (let n = 1; n < 9; n++) for (const a of R(n)) for (const b of R(n)) for (const c of R(n)) { const m = (a, b) => X.third(a, b, n); assert(m(a, a) === a && m(a, m(a, b)) === b && m(a, m(b, c)) === m(m(a, b), m(a, c))); }
for (const n of [3, 5, 7, 11, 13]) for (const p of [3, 5, 7, 11, 13]) { let k = 0; for (const a of R(p)) for (const b of R(p)) { let [u, v] = [a, b]; for (let i = 0; i < n; i++) [u, v] = [v, X.third(v, u, p)]; if (u === a && v === b) k++; } eq(k, n === p ? p * p : p); }
{ let k = 0; for (const a of R(3)) for (const b of R(3)) if (X.third(b, a, 3) === a && X.third(a, b, 3) === b) k++; eq(k, 3); }
{ // which table survives which move
  const good = X.TABLES.map((t) => [1, 2, 3].map((v) => R(27).every((i) => { const [l, r] = X.ends(v, [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)], t.mul); return l === r; })));
  same(good, [[true, true, true], [false, false, false], [true, true, true], [true, false, true]]);
}

// from a single thing
const T = R(33).map((N) => N && X.laver(N));
same(R(33).filter((N) => N && !X.fails(T[N])), [1, 2, 4, 8, 16, 32]);
same([1, 2, 4, 8, 16, 32].map((N) => X.beginning(T[N], 1).length), [1, 1, 2, 4, 4, 8]);
same([64, 128, 256, 512, 1024, 2048, 4096].map((N) => X.beginning(X.laver(N), 1).length), [8, 8, 8, 16, 16, 16, 16]);
same(T[4].slice(1).map((r) => r.slice(1)), [[2, 4, 2, 4], [3, 4, 3, 4], [4, 4, 4, 4], [1, 2, 3, 4]]);
for (const N of R(33).slice(1)) for (let a = 1; a < N; a++) { const b = X.beginning(T[N], a); assert(b.every((v, i) => !i || v > b[i - 1]) && T[N].length && T[N][a].slice(1).every((v, i) => v === b[i % b.length])); }

// school
{
  const A = R(12), p = (a, b) => X.PLUS[a][b], t = (a, b) => X.TIMES[a][b], e = (a, b) => X.POWER[a][b];
  for (const O of [X.PLUS, X.TIMES, X.POWER]) assert(O.length === 12 && O.every((r) => r.length === 12 && r.every((v) => v >= 0)));
  for (const x of A) { assert(t(0, x) === x && e(x, 0) === x && e(0, x) === 0); for (const y of A) { assert(p(x, y) === p(y, x) && t(x, y) === t(y, x)); for (const z of A) assert(p(p(x, y), z) === p(x, p(y, z)) && t(t(x, y), z) === t(x, t(y, z)) && t(x, p(y, z)) === p(t(x, y), t(x, z)) && e(x, p(y, z)) === t(e(x, y), e(x, z)) && e(t(x, y), z) === t(e(x, z), e(y, z)) && e(e(x, y), z) === e(x, t(y, z))); } }
  const bad = A.flatMap((x) => A.map((y) => [x, y])).filter(([x, y]) => { const w = X.wilkie(x, y); return w.left !== w.right; });
  same(bad, [[4, 8]]);
  same([X.wilkie(4, 8).left, X.wilkie(4, 8).right].map((v) => X.THINGS[v]), ["h", "4"]);
  for (let x = 1n; x < 7n; x++) for (let y = 1n; y < 7n; y++) { const [P, Q, Rr, S] = [1n + x, 1n + x + x * x, 1n + x ** 3n, 1n + x * x + x ** 4n]; assert.equal((P ** y + Q ** y) ** x * (Rr ** x + S ** x) ** y, (P ** x + Q ** x) ** y * (Rr ** y + S ** y) ** x); }
}

// the four problems
{
  const law = (T, n) => R(n).every((x) => T[x][x] === x && R(n).every((y) => T[T[x][y]][x] === x && R(n).every((z) => T[T[x][y]][z] === T[x][T[y][z]])));
  const kinds = (n) => { const seen = new Set(); let k = 0; const perms = (l) => (l.length ? l.flatMap((a) => perms(l.filter((b) => b !== a)).map((p) => [a, ...p])) : [[]]); for (const T of tables(n)) if (law(T, n) && !seen.has(String(T))) { k++; for (const p of perms(R(n))) { const V = X.blank(n); for (const i of R(n)) for (const j of R(n)) V[p[i]][p[j]] = p[T[i][j]]; seen.add(String(V)); } } return k; };
  same([1, 2, 3].map(kinds), [1, 2, 2]);
}
for (let n = 1; n < 60; n++) {
  const good = R(n * n).map((v) => [v % n, Math.floor(v / n)]).filter(([a, b]) => (a + b * b) % n === 0 && (a * b - 1) % n === 0);
  assert(good.some(([a, b]) => (a + 1) % n === 0 && (b + 1) % n === 0));
  if (n > 1 && R(n).slice(2).every((d) => n % d)) assert.equal(good.some(([a, b]) => a !== b), n % 3 === 1);
}
{ const v = (a, b, x, y) => (((a * x + b * y) % 7) + 7) % 7; for (const x of R(7)) for (const y of R(7)) eq(v(5, 3, x, v(5, 3, y, x)), y); }
