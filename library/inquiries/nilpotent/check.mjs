// Tests by numbers of what the text and the pieces of "Taking turns" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, times, words } = X, eq = assert.deepEqual, sum = (l) => l.reduce((a, b) => a + b, 0), C = X.binom;
const at = (w, x) => range(w.length).filter((i) => w[i] === x).map((i) => i + 1);

// ---- who goes first
eq(X.shares("abababab", (i) => 8 - i), [20, 16]);
eq(X.shares("abba", (i) => 4 - i), [5, 5]);
const eight = words(8), half = eight.filter((w) => at(w, "a").length === 4);
eq(half.filter((w) => X.fair(w)[0]).length, 8);
eq(eight.filter((w) => X.fair(w).every(Boolean)).sort(), ["abbabaab", "baababba"]);
for (const w of words(9).concat(eight, words(5))) { const p = at(w, "a").length; assert.equal(sum(at(w, "a")), (p * (p + 1)) / 2 + times(w, "ba")); assert.equal(times(w, "ab") + times(w, "ba"), p * (w.length - p)); }
eq([times("abba", "ab"), times("abba", "ba"), times("abba", "abb"), times("baab", "abb")], [2, 2, 1, 0]);

// ---- two swaps
for (const n of range(9)) assert.equal(new Set(words(n).map((w) => [times(w, "a"), times(w, "ab")].join())).size, C(n + 1, 3) + n + 1);
assert.equal(C(9, 3) + 9, 93);
{ // the law on three numbers, for all words with at most eight letters: double exchanges connect
  for (const n of [4, 5, 6, 7, 8]) {
    const all = words(n), key = (w) => [times(w, "a"), times(w, "ab")].join(), seen = new Set(), groups = new Set();
    for (const w of all) if (!seen.has(w)) {
      assert(!groups.has(key(w)), w), groups.add(key(w));
      const todo = [w]; seen.add(w);
      for (const u of todo) for (const i of range(n - 1)) if (u[i] !== u[i + 1]) { const v = X.exchange(u, i); for (const j of range(n - 1)) if (v[j] !== v[j + 1] && v[j] !== u[i]) { const t = X.exchange(v, j); if (key(t) === key(u) && !seen.has(t)) seen.add(t), todo.push(t); } }
    }
  }
}
for (const [u, v] of X.swaps) { // each puzzle can be solved by the rules of the piece, in more than two exchanges
  assert.equal(times(u, "ab"), times(v, "ab")), assert.equal(times(u, "a"), times(v, "a"));
  const far = new Map([[u, 0]]), todo = [u];
  for (const w of todo) for (const i of range(w.length - 1)) if (X.allowed(w, i, u)) { const t = X.exchange(w, i); if (!far.has(t)) far.set(t, far.get(w) + 1), todo.push(t); }
  assert(far.get(v) > 2, `${u} ${v} ${far.get(v)}`);
}

// ---- longer pieces
for (const k of range(6)) { const u = X.turn(k), v = X.other(u); assert.equal(X.parts(u, v), k + 1); if (k) assert.equal(times(u, "a" + "b".repeat(k)) - times(v, "a" + "b".repeat(k)), 2 ** (((k - 1) * (k - 2)) / 2)); }
assert.equal(X.turn(3), "abbabaab");
eq([at("abbabaab", "a"), at("abbabaab", "b")], [[1, 4, 6, 7], [2, 3, 5, 8]]);
for (const k of [1, 2, 3, 4, 5, 6]) { const u = X.turn(k); for (const d of range(k)) assert.equal(sum(at(u, "a").map((i) => i ** d)), sum(at(u, "b").map((i) => i ** d))); assert.notEqual(sum(at(u, "a").map((i) => i ** k)), sum(at(u, "b").map((i) => i ** k))); }
{ // shortest pairs: 2, 4, 7, 12
  const least = (k) => { for (let n = 1; ; n++) { const m = new Map(), out = []; for (const w of words(n)) { const c = range(k).flatMap((j) => words(j + 1).map((p) => times(w, p))).join(); m.has(c) ? out.push([m.get(c), w]) : m.set(c, w); } if (out.length) return [n, out]; } };
  eq(least(1)[0], 2); eq(least(2), [4, [["abba", "baab"]]]);
  const three = least(3); eq(three[0], 7); assert(three[1].some(([u, v]) => u === "abbaaab" && v === "baaabba"));
  const deep = (w) => range(4).flatMap((j) => words(j + 1).map((p) => times(w, p))).join(); // for 4 only the ends are searched here
  const m = new Map(); let found = 0; for (const n of [11, 12]) { m.clear(); found = 0; for (const w of words(n)) if (at(w, "a").length * 2 <= n) { const q = [times(w, "a"), times(w, "ab"), times(w, "aab"), times(w, "abb")].join(); m.has(q) ? m.get(q).push(w) : m.set(q, [w]); } for (const l of m.values()) if (l.length > 1) found += l.length - new Set(l.map(deep)).size; assert.equal(found > 0, n === 12); }
}
eq(X.saysLedger("abba", "baab"), "They agree up to length $2$ and differ at length $3$.");

// ---- keys that act
const cls = (n) => { // the smallest number of rounds, by centres
  let G = X.elements(n), Z = new Set(["0,0"]), k = 0;
  const bracket = (g, h) => X.then_(n, X.then_(n, X.then_(n, g, h), X.inverse(n, g)), X.inverse(n, h));
  for (;;) { if (Z.size === G.length) return k; const next = G.filter((g) => G.every((h) => Z.has(String(bracket(g, h))))); if (next.length === Z.size) return Infinity; (Z = new Set(next.map(String))), k++; }
};
eq([4, 8, 16, 32, 3, 12, 6, 5].map(cls), [2, 3, 4, 5, Infinity, Infinity, Infinity, Infinity]);
for (const n of [3, 4, 6, 8]) { // the same number by turns: all pairs that can still be reached after k rounds
  const G = X.elements(n), k0 = cls(n); let S = G.flatMap((x) => G.map((y) => [x, y])), key = (p) => p.join("|"), k = 0;
  const done = () => S.every(([u, v]) => X.same(u, v));
  while (!done() && k < 7) { const m = new Map(); for (const [u, v] of S) for (const z of G) { const t = [X.then_(n, X.then_(n, u, z), v), X.then_(n, X.then_(n, v, z), u)]; m.set(key(t), t); } (S = [...m.values()]), k++; }
  assert.equal(k, k0 === Infinity ? 7 : k0);
}
for (const n of [3, 4, 8]) for (const g of X.elements(n)) for (const h of X.elements(n)) for (const i of range(n)) { const act = ([r, s], j) => (((s ? r - j : r + j) % n) + n) % n; assert.equal(act(X.then_(n, g, h), i), act(h, act(g, i))); }

// ---- undoing
const D = (w) => X.depth(w, 6);
eq(["a", "abAB", "abbaBAAB", "aa", ""].map(D), [1, 2, 3, 1, 0]);
{ // shortest reduced words of depth 1, 2, 3, 4: 1, 4, 8, 14 (words are cut in the middle, and halves with equal expressions are looked for)
  const least = (k) => { const L = [new Map([["", [""]]])]; let cur = [""];
    for (let n = 1; ; n++) {
      cur = cur.flatMap((w) => [..."aAbB"].filter((c) => !w || w.at(-1) === c || w.at(-1).toLowerCase() !== c.toLowerCase()).map((c) => w + c));
      const m = new Map(); for (const w of cur) { const e = [...X.series(w, k - 1)].filter(([p]) => p).sort(([a], [b]) => (a < b ? -1 : 1)).join(";"); m.has(e) ? m.get(e).push(w) : m.set(e, [w]); }
      L.push(m);
      for (const s of [n - 1, n]) for (const [e, l] of m) for (const u of l) for (const v of L[s].get(e) ?? []) if (u !== v && (!v || u.at(-1) !== v.at(-1))) return n + s;
    } };
  eq([1, 2, 3, 4].map(least), [1, 4, 8, 14]);
}
const undo = (w) => [...w].reverse().map((c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase())).join("");
assert.equal(X.lowest("abAB", 2), "ab -ba");
for (const k of [1, 2, 3]) assert(D(X.reduce(X.turn(k) + undo(X.other(X.turn(k))))) === k + 1);

// ---- the clock
for (const p of X.primes) for (const k of [1, 2, 3, 4, 5, 6]) { let q = 1; while (q <= k) q *= p; assert.equal(range(60).map((i) => i + 1).find((n) => !X.clock(n, p, k).some(Boolean)), q); }
eq(X.saysClock(8, 2, 3), "Everything looks as at the beginning, but this was already so after $4$ presses.");

// ---- shares of pairs, two-letter turns, cubes
const share = (n) => { const G = X.elements(n); return G.flatMap((g) => G.map((h) => +X.same(X.then_(n, g, h), X.then_(n, h, g)))).reduce((a, b) => a + b) / G.length ** 2; };
eq([share(4), share(3)], [5 / 8, 1 / 2]);
{ // the group of cubes: the difference in [[a,b],c] is not a multiple of the sum of the six products
  const inv = (w) => undo(w), u = "abAB", w = u + "c" + inv(u) + "C", s = X.series(w, 3, "abc");
  eq([...s].filter(([m]) => m.length).sort(), [["abc", 1], ["bac", -1], ["cab", -1], ["cba", 1]]);
}

// ---- the problems at the end
const three = (k, r = 0) => (k ? range(3).map((i) => three(k - 1, (r + i) % 3)).join("") : "abc"[r]);
assert.equal(three(2), "abcbcacab");
eq(["a", "b", "c"].map((x) => at(three(2), x)), [[1, 6, 8], [2, 4, 9], [3, 5, 7]]);
eq(new Set(["a", "b", "c"].map((x) => sum(at(three(3), x).map((i) => (28 - i) ** 2)))).size, 1);
range(27).forEach((i) => assert.equal(three(3)[i], "abc"[sum([...i.toString(3)].map(Number)) % 3]));
for (const w of words(9)) if (times(w, "ab") === times(w, "ba")) assert(["aab", "baa", "abb", "bba"].every((p) => times(w, p) === times(w, [...p].reverse().join(""))));
for (const w of words(7)) assert.equal(times(w, "a") * times(w, "ab"), times(w, "ab") + 2 * times(w, "aab") + times(w, "aba"));
console.log("nilpotent: all tests passed");
