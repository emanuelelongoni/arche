// Tests the mathematics of the pieces and, by numbers, the claims of the text that a computer can test.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range } = X;
const bits = (n) => range(2 ** n).map((k) => range(n).map((i) => (k >> i) & 1)), signs = (n) => bits(n).map((l) => l.map((b) => 1 - 2 * b));
const near = (x, y = 0, e = 1e-9) => assert(Math.abs(x - y) < e, `${x} ${y}`);

// nine signs and the star: all wishes but any one can be kept, never all
for (const [wishes, n] of [[X.TABLE, 9], [X.STAR, 10]]) {
  const got = new Set(signs(n).map((s) => X.kept(wishes, s).map(Number).join("")));
  assert(!got.has("1".repeat(wishes.length)));
  range(wishes.length).forEach((i) => assert(got.has(range(wishes.length).map((j) => +(i !== j)).join(""))));
  range(n).forEach((b) => assert.equal(wishes.filter(([l]) => l.includes(b)).length, 2));
  assert(signs(n).every((s) => !X.tell(wishes, s).includes("undefined")));
}
// neither piece begins near its goal
for (const [wishes, n, l] of [[X.TABLE, 9, X.FIRST.signs], [X.STAR, 10, X.FIRST.star]]) assert(X.kept(wishes, range(n).map((i) => (l.includes(i) ? -1 : 1))).filter(Boolean).length < wishes.length - 1);
// other wishes for the table: exactly if the two products agree
for (const w of signs(6)) assert.equal(signs(9).some((s) => X.TABLE.every(([l], i) => l.reduce((a, b) => a * s[b], 1) === w[i])), w[0] * w[1] * w[2] === w[3] * w[4] * w[5]);
// the plan for two rooms fails for one question
assert.equal(X.kept(X.TABLE, [1, 1, 1, 1, 1, 1, 1, 1, 1]).filter(Boolean).length, 5);

// the party: all trees
const parties = bits(3).map(([a, b, c]) => ({ a, b, c }));
const holds = ([l], x) => l.every(([p, v]) => x[p] === v);
assert.deepEqual(range(6).map((i) => parties.filter((x) => X.RULES.every((r, j) => holds(r, x) === (i === j))).length), [1, 1, 1, 1, 1, 1]);
const trees = (path) => (X.violated(path) >= 0 ? [null] : ["a", "b", "c"].filter((p) => !path.some(([q]) => p === q)).flatMap((ask) => trees([...path, [ask, 0]]).flatMap((l) => trees([...path, [ask, 1]]).map((r) => ({ ask, sides: [l, r] })))));
const sizes = {};
for (const t of trees([])) {
  const e = X.ends(t);
  (sizes[t.ask] ??= new Set()).add(e.length);
  for (const x of [{ a: 0.3, b: -2, c: 1.7 }, { a: 5, b: 0.5, c: 0.5 }]) near(e.reduce((s, p) => s + X.value(p, x), 0), 1);
  assert(e.every((p) => X.violated(p) >= 0));
}
for (const p of "abc") assert.deepEqual([...sizes[p]], [6]);
console.log("ends of the trees:", Object.entries(sizes).map(([k, v]) => k + " " + [...v].sort()).join("; "));

// the basic polynomials have the sum 1
const S = [2, 5, -1, 7], ell = (s, x) => S.filter((t) => t !== s).reduce((p, t) => (p * (x - t)) / (s - t), 1);
for (const x of [0.3, 11, -4]) near(S.reduce((a, s) => a + ell(s, x), 0), 1);

// x + y = 1, xy = 1, x^3 + y^3 = 1
for (const [x, y] of [[0.3, 2], [-1, 4], [1.5, 1.5]]) near((x + y) ** 3 - 1 - (x ** 3 + y ** 3 - 1) - 3 * (x * y * (x + y) - 1), 3);
assert([2 + 2, 4, 16].every((n) => n % 3 === 1));
for (const r of X.ROOTS) near(Math.hypot(...X.left(r)));
near(0.7 * (0.7 + 3 - 1) - (0.7 * 3 - 1), 0.49 - 0.7 + 1);

// the dominoes
const cut = (a, b) => (b - a < 2 ? [] : [(a + b) / 2, ...cut(a, (a + b) / 2), ...cut((a + b) / 2, b)]);
assert.equal(X.degree(cut(0, 16)), 6);
assert.equal(X.degree(range(15).map((i) => i + 1)), 17);
assert.equal(X.degree(cut(0, 1024), 1024), 12);
assert.equal(X.degree([8]), null);
const best = (n, m = {}) => (n < 2 ? 2 : (m[n] ??= 1 + Math.min(...range(n - 1).map((i) => Math.max(best(i + 1, m), best(n - 1 - i, m))))));
assert.equal(best(16), 6);

// the ghost of seven people, and of five: the sums over all partners, and that two pairs with one common person give 0, each multiplied by products of pairs, up to k pairs in all
for (const n of [5, 7]) {
  const k = (n - 1) / 2, E = range(n).flatMap((i) => range(n).filter((j) => j > i).map((j) => [i, j])), v = [1];
  range(k).forEach((s) => v.push(v[s] / (2 * k - 2 * s)));
  const L = (m) => {
    const d = [...new Set(m)].map((e) => E[e]), who = d.flat();
    return new Set(who).size < who.length ? 0 : v[d.length];
  };
  const id = (i, j) => E.findIndex(([a, b]) => a === Math.min(i, j) && b === Math.max(i, j));
  let ms = [[]];
  for (const d of range(k)) {
    for (const m of ms) for (const i of range(n)) near(range(n).filter((j) => j !== i).reduce((s, j) => s + L([...m, id(i, j)]), 0), L(m));
    if (d < k - 1) for (const m of ms) for (const e of range(E.length)) for (const f of range(e)) if (E[e].some((i) => E[f].includes(i))) near(L([...m, e, f]), 0);
    if (d < k - 1) ms = ms.flatMap((m) => range(E.length).map((e) => [...m, e]));
  }
  if (n === 7) near(v[1] - 1 / 6), near(v[2] - 1 / 24), near(v[3] - 1 / 48);
}
const fit = X.OFFER[0].flatMap((a) => X.OFFER[1].flatMap((b) => X.OFFER[2].map((c) => [a, b, c]))).filter((v) => [0, 1, 2].every((s) => X.agrees(v, s)));
assert.deepEqual(fit, [[6, 24, 48]]);
assert(!X.agrees([6, 24, 48], 3) && !X.agrees(X.OFFER.map((l) => l.at(-1)), 0));

// four cards
const run = (l, s = X.START) => l.reduce((t, i) => X.ACTIONS[i](t), s), txt = JSON.stringify, over = X.START.map(([c]) => [c, -1]);
for (const [l, want] of X.TABLE) for (const o of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]) assert.equal(txt(run(o.map((i) => l[i]))), txt(want === 1 ? X.START : over));
range(9).forEach((i) => assert.equal(txt(run([i, i])), txt(X.START)));
for (const i of range(9)) for (const j of range(9)) {
  const line = i === j || Math.floor(i / 3) === Math.floor(j / 3) || i % 3 === j % 3;
  assert.equal(txt(run([i, j])) === txt(run([j, i])), line, "two actions change places exactly if they stand in one line");
}
assert.equal(X.seen(X.START), "Every card is as it was at the beginning.");
assert.equal(X.seen(over), "Every card is at its first place, and all four are turned over.");
{ // every state that can be reached gives a sentence without a hole
  const all = new Map([[txt(X.START), X.START]]);
  for (const s of all.values()) X.ACTIONS.forEach((f) => all.set(txt(f(s)), f(s)));
  for (const s of all.values()) assert(!/undefined|NaN/.test(X.seen(s)));
  assert.equal(all.size, 32);
}

// real reasons
for (const x of [-2, 0.4, 1, 3]) {
  near(X.f(x), (x * x - 1) ** 2 + 2 * (x - 1) ** 2 + 0.2);
  near(-1, 5 * (x * x - 1) ** 2 + 10 * (x - 1) ** 2 - 5 * X.f(x), 1e-7);
  for (const t of [0.3, 1, 1.8]) near((x * x - t) ** 2 + X.rest(t, x), X.f(x));
}
for (const t of [0.3, 1, 1.8]) near(X.rest(t, 1 / t), X.lowest(t));
assert(X.lowest(0.3) < 0 && X.lowest(1) > 0 && X.lowest(0.1) < 0 && X.lowest(2) < 0);
// a product of two sums of two squares, and three people who all want different sides
for (const [a, b, c, d] of [[1, 2, 3, 4], [-2, 0.5, 3, -1], [0, 1, -1, 2]]) {
  near((a * a + b * b) * (c * c + d * d), (a * c - b * d) ** 2 + (a * d + b * c) ** 2);
  const list = [a * a - 1, b * b - 1, c * c - 1, 2 * (a * b + 1), 2 * (b * c + 1), 2 * (c * a + 1)];
  near(((a + b + c) ** 2 - list.reduce((s, x) => s + x, 0)) / 3, -1);
}

// four letters and four numbers on the places of the cards
const mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0))), lin = (...l) => range(4).map((i) => range(4).map((j) => l.reduce((s, [c, M]) => s + c * M[i][j], 0)));
const matrix = (f) => range(4).map((p) => range(4).map((c) => { const [d, s] = f(X.START)[p]; return d === c ? s : 0; }));
const [a, p, , q, a2] = X.ACTIONS.slice(0, 5).map(matrix), r = Math.SQRT1_2, b = lin([r, p], [r, q]), b2 = lin([r, p], [-r, q]), one = lin([1, range(4).map((i) => range(4).map((j) => +(i === j)))]);
const same = (A, B) => A.forEach((l, i) => l.forEach((x, j) => near(x, B[i][j])));
for (const M of [a, a2, b, b2]) same(mul(M, M), one), M.forEach((l, i) => l.forEach((x, j) => near(x, M[j][i])));
for (const M of [a, a2]) for (const N of [b, b2]) same(mul(M, N), mul(N, M));
const T = lin([1, mul(a, b)], [1, mul(a, b2)], [1, mul(a2, b)], [-1, mul(a2, b2)]);
same(mul(T, [[1], [0], [0], [1]]).map((l) => l), [[1], [0], [0], [1]].map(([x]) => [2 * Math.SQRT2 * x]));
const u = lin([1, a], [-r, b], [-r, b2]), w = lin([1, a2], [-r, b], [r, b2]);
same(lin([r, mul(u, u)], [r, mul(w, w)]), lin([2 * Math.SQRT2, one], [-1, T]));
assert.equal(Math.max(...signs(4).map(([x, y, z, t]) => x * z + x * t + y * z - y * t)), 2);

// the star with eight cards at the corners of a cube
{
  const at = range(8), bit = (p, i) => (p >> i) & 1, x = (i) => (s) => at.map((p) => s[p ^ (1 << i)]), z = (i) => (s) => at.map((p) => (bit(p, i) ? [s[p][0], -s[p][1]] : s[p]));
  const all = (...l) => (s) => l.reduce((t, f) => f(t), s), [x1, x2, x3] = range(3).map(x), [z1, z2, z3] = range(3).map(z), home = at.map((p) => [p, 1]), J = at.map((p) => [p, -1]);
  const l = [[x1, x2, x3, all(x1, x2, x3)], [x1, z2, z3, all(x1, z2, z3)], [z1, x2, z3, all(z1, x2, z3)], [z1, z2, x3, all(z1, z2, x3)]], fifth = l.map((q) => q[3]);
  const orders = (q) => (q.length ? q.flatMap((f, i) => orders(q.filter((_, j) => j !== i)).map((o) => [f, ...o])) : [[]]);
  for (const [q, want] of [...l.map((q) => [q, home]), [fifth, J]]) for (const o of orders(q)) assert.equal(txt(all(...o)(home)), txt(want));
  for (const f of l.flat()) assert.equal(txt(f(f(home))), txt(home));
}
for (const [x, y] of [[0.3, 5], [-2, 1.5]]) near((x * (x + y - 1) - (x * y - 1) - (x + 1) * (x - 2)) / 3, 1);

// whole numbers
for (const m of range(400).map((i) => i + 1)) assert(range(m).some((x) => ((2 * x + 1) * (3 * x + 1)) % m === 0));
// odd distances: the table modulo 8
const det3 = ([[a, b, c], [d, e, f], [g, h, i]]) => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
assert.equal(det3([[2, 1, 1], [1, 2, 1], [1, 1, 2]]), 4);
assert(range(50).every((k) => (2 * k + 1) ** 2 % 8 === 1));
// pigeons: with free holes counted as squares
for (const x of bits(6)) {
  const s = [x[0] + x[2] + x[4], x[1] + x[3] + x[5]], pairs = [0, 1].map((h) => x[h] * x[2 + h] + x[h] * x[4 + h] + x[2 + h] * x[4 + h]);
  near((1 - s[0]) ** 2 + (1 - s[1]) ** 2, 2 - s[0] - s[1] + 2 * (pairs[0] + pairs[1]));
}
console.log("Nothing to find: all calculations agree");
