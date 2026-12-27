// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, has } = X;
let seed = 23;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);

// translations of questions: from three houses to two guests, all tables of 8 questions with 4 answers each
{
  let all = 0, or = 0;
  for (let s = 0; s < 4 ** 8; s++) {
    const T = (q) => Math.floor(s / 4 ** q) % 4;
    if (T(0)) continue;
    const ors = range(8).every((p) => range(8).every((q) => T(p | q) === (T(p) | T(q))));
    if (ors) or++;
    if (ors && range(8).every((p) => T(7 - p) === 3 - T(p) && range(8).every((q) => T(p & q) === (T(p) & T(q))))) all++;
  }
  assert.equal(all, 3 ** 2);
  assert.equal(or, 2 ** 6);
}
// plans
const orderOf = (before) => { const b = before.map((l) => new Set(l)); for (const _ of b) b.forEach((s) => [...s].forEach((i) => b[i].forEach((k) => s.add(k)))); return b; };
{
  assert.deepEqual(Object.values(X.plans).map((p) => X.states(p.before).length), [8, 5, 10, 16]);
  const some = () => { const n = 1 + int(4); return range(n).map((j) => range(j).filter(() => rnd() < 0.4)); };
  for (let t = 0; t < 200; t++) {
    const before = some(), S = X.states(before), C = X.covers(S), J = S.filter((s) => C.filter((c) => c[1] === s).length === 1), b = orderOf(before);
    assert.deepEqual(J.sort((x, y) => x - y), before.map((_, j) => (1 << j) | [...b[j]].reduce((s, i) => s | (1 << i), 0)).sort((x, y) => x - y));
    assert(before.some((_, j) => 2 * S.filter((s) => has(s, j)).length >= S.length) && before.some((_, j) => 2 * S.filter((s) => has(s, j)).length <= S.length));
  }
  // maps of plans are translations of states, for small plans
  for (let t = 0; t < 25; t++) {
    const P = some().slice(0, 2), Q = some().slice(0, 2), p = orderOf(P), q = orderOf(Q), SP = X.states(P), SQ = X.states(Q);
    const maps = range(Q.length ** P.length).map((s) => P.map((_, i) => Math.floor(s / Q.length ** i) % Q.length)).filter((f) => p.every((l, j) => [...l].every((i) => f[i] === f[j] || q[f[j]].has(f[i])))).length;
    const full = 2 ** Q.length - 1;
    const hs = range(SP.length ** SQ.length).map((s) => Object.fromEntries(SQ.map((T, i) => [T, SP[Math.floor(s / SP.length ** i) % SP.length]]))).filter((h) => h[0] === 0 && h[full] === 2 ** P.length - 1 && SQ.every((a) => SQ.every((c) => h[a | c] === (h[a] | h[c]) && h[a & c] === (h[a] & h[c])))).length;
    assert.equal(hs, maps);
  }
}
// mazes
{
  for (let t = 0; t < 3000; t++) {
    const m = 2 + int(3), n = 2 + int(3), P = X.places(m, n), w = P.map(() => rnd() < 0.3 + 0.4 * rnd()), z = X.maze(m, n, w);
    assert.equal(P.length, m * n - 1 + (m - 1) * (n - 1));
    assert.equal(z.rooms.count === 1, !z.posts.ring);
    assert.equal(z.posts.count === 1, !z.rooms.ring);
  }
}
// the bill, and the slopes
{
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1];
  for (let t = 0; t < 50; t++) { const q = X.forward([int(6), int(6)]), p = X.backward([1 + int(5), 1 + int(5)]); assert(dot(q[0], p[0]) === dot(q[1], p[1]) && dot(q[1], p[1]) === dot(q[2], p[2])); }
  for (let t = 0; t < 200; t++) {
    const S = range(6).map((k) => { const names = ["x", "y", "z", ...range(k).map((i) => `s${i}`)]; return [`s${k}`, "+-*"[int(3)], names[int(names.length)], names[int(names.length)]]; });
    for (const T of [S, X.steps]) {
      const i = { x: int(5) - 2, y: int(5) - 2, z: int(5) - 2 }, p = X.prices(X.values(i, T), T.length, T), end = T.at(-1)[0], h = 1e-5;
      for (const k in i) { const slope = (X.values({ ...i, [k]: i[k] + h }, T)[end] - X.values({ ...i, [k]: i[k] - h }, T)[end]) / (2 * h); assert(Math.abs(slope - p[k]) < 1e-3 * (1 + Math.abs(p[k]))); }
    }
  }
}
// divisors
for (const a of X.divisors(60)) for (const b of X.divisors(60)) {
  assert.equal(60 / X.gcd(a, b), X.lcm(60 / a, 60 / b));
  for (const c of X.divisors(60)) assert.equal(X.lcm(a, X.gcd(b, c)), X.gcd(X.lcm(a, b), X.lcm(a, c)));
}
// subgroups and partners
for (const [m, n] of [[4, 2], [3, 3], [6, 2], [4, 4], [6, 4]]) {
  const S = X.subgroups(m, n), many = (d) => S.filter((H) => H.length === d).length;
  assert.equal(new Set(S.map((H) => X.partner(m, n, H).join())).size, S.length);
  for (const H of S) assert.equal(H.length * X.partner(m, n, H).length, m * n);
  for (const d of X.divisors(m * n)) assert.equal(many(d), many((m * n) / d));
}
// three votes, and the numbers of Dedekind
{
  const rules = (n) => { let c = 0, own = 0; const N = 2 ** n; for (let f = 0; f < 2 ** N; f++) if (range(N).every((s) => range(n).every((i) => has(f, s) <= has(f, s | (1 << i))))) { c++; if (range(N).every((s) => has(f, s) !== has(f, N - 1 - s))) own++; } return [c, own]; };
  assert.deepEqual([1, 2, 3, 4].map((n) => rules(n)[0]), [3, 6, 20, 168]);
  assert.equal(rules(3)[1], 4);
  assert.equal("286386577668298411128469151667598498812366".length, 42);
}
// slack
{
  const J = { A: [3, []], B: [2, []], C: [4, ["A"]], D: [1, ["A", "B"]], E: [2, ["C", "D"]] }, early = {}, late = {};
  for (const j in J) early[j] = Math.max(0, ...J[j][1].map((i) => early[i] + J[i][0]));
  const end = Math.max(...Object.keys(J).map((j) => early[j] + J[j][0]));
  for (const j of Object.keys(J).reverse()) late[j] = Math.min(end, ...Object.keys(J).filter((k) => J[k][1].includes(j)).map((k) => late[k])) - J[j][0];
  assert.equal(end, 9);
  assert.deepEqual(Object.keys(J).map((j) => late[j] - early[j]), [0, 4, 0, 3, 0]);
}
console.log("forgetting: all right");
