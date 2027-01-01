// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), key = (v) => v.flat(3).map(String).join();
const id = (M, e = 1e-9) => M.every((v, i) => Math.abs(v - [1, 0, 0, 1][i]) < e);
// one past
for (let x = 1; x <= 40; x++) for (let y = 1; y <= 40; y++) if (X.gcd(x, y) === 1) assert.deepEqual(X.run(X.past(x, y), [1, 1]), [x, y]);
assert.equal(X.past(17, 12), "abbaab");
{ let p = [1, 1]; const l = [[1, 1]]; for (const s of [..."abbaab"].reverse()) l.push((p = X.step(s, p))); assert.equal(l.reverse().join(" "), "17,12 5,12 5,7 5,2 3,2 1,2 1,1"); }
const F = [0, 1, 1]; while (F.length < 60) F.push(F.at(-1) + F.at(-2));
for (let n = 0; n <= 12; n++) {
  const P = X.words(n, "ab").map((w) => X.run(w, [1, 1]));
  assert.equal(new Set(P.map(String)).size, 2 ** n), assert.equal(P.flat().reduce((a, b) => a + b, 0), 2 * 3 ** n), assert.equal(Math.max(...P.flat()), F[n + 2]);
}
assert.deepEqual(["", "a", "b", "aa", "ab", "ba", "bb"].map((w) => X.run(w, [1, 1]).join("/")).sort(), ["1/1", "2/1", "1/2", "3/1", "2/3", "3/2", "1/3"].sort());
for (const [u, v] of [[17, 12], [7, 18], [19, 11], [12, 19]]) assert.equal(X.gcd(u, v), 1);
// bricks: the method against trying, for all sets of two or three short words
const W = [1, 2, 3].flatMap((n) => X.words(n, "ab"));
const reads = (b, t) => (t ? b.reduce((s, u) => s + (t.startsWith(u) ? reads(b, t.slice(u.length)) : 0), 0) : 1);
const texts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap((n) => X.words(n, "ab"));
for (let i = 0; i < W.length; i++) for (let j = 0; j < i; j++) {
  const b = [W[i], W[j]];
  assert.equal(X.twice(b) !== null, X.root(...b) !== null), assert.equal(X.remnants(b).includes(""), X.root(...b) !== null);
  assert.equal(texts.some((t) => reads(b, t) > 1), X.root(...b) !== null);
  if (X.root(...b)) for (const u of b) assert.equal(X.root(...b).repeat(u.length / X.root(...b).length), u);
}
for (let i = 0; i < W.length; i++) for (let j = 0; j < i; j++) for (let k = 0; k < j; k++) { const b = [W[i], W[j], W[k]], t = X.twice(b); assert.equal(X.remnants(b).includes(""), t !== null); if (t) assert(reads(b, t[0].map((q) => b[q]).join("")) > 1); }
assert.equal(X.twice(["a", "a"]), null), assert.deepEqual(X.remnants(["a", "a"]), []), assert.equal(X.twice(["a", "a", "ab", "bb"]), null); // a brick that is given twice counts once
assert.equal(reads(["a", "ab", "ba"], "aba"), 2);
assert.deepEqual(X.lists.map((b) => { const t = X.twice(b); return t && t[0].map((i) => b[i]).join("").length; }), [10, null, 10, null]);
for (let n = 1; n < 8; n++) assert.equal(reads(["a", "ab", "bb"], "a" + "b".repeat(n)), 1);
assert.deepEqual([X.bricksSay(["a"], []), X.bricksSay(["a", "ab"], ["aab"]), X.bricksSay(["aba"], ["ab"])], ["Now lay another brick below.", "Both rows are aab. It can be read in two ways.", "a sticks out above."]);
// a first brick beside which no other brick fits is spoken of, and only then: compared with a trial of all bricks
for (const list of X.lists) for (const b of list) {
  const fits = list.some((c) => c !== b && (b.startsWith(c) || c.startsWith(b)));
  for (const says of [X.bricksSay([b], [], list), X.bricksSay([], [b], list)]) assert.equal(says.startsWith("Now lay"), fits, b);
}
assert.deepEqual(X.lists.map((list) => list.filter((b) => !X.canBegin([b], list)).join()), ["baab", "", "bab", "bb"]);
// machines
for (const k of ["half", "thirds"]) { const { l, m, exact } = X.kinds[k]; assert.equal(l + m <= 1, k === "half"); const s = new Set(); for (let n = 0; n <= 10; n++) for (const w of X.words(n)) s.add(key(X.machine(w, ...exact))); assert.equal(s.size, 2 ** 11 - 1); }
assert(X.sameMap("TDD", "DTT", X.kinds.gold));
{ const seen = X.words(2); assert(!seen.some((u) => seen.some((v) => u !== v && X.sameMap(u, v, X.kinds.gold)))); }
const late = X.late.map((w) => key(X.machine(w, ...X.kinds.late.exact)));
assert.deepEqual(late, Array(2).fill("32768,6591796875,242996824,146484375")), assert.deepEqual(X.late.map((w) => w.length), [27, 27]);
assert.equal(2 ** 26, 67108864);
{ // no two of the histories with equally many steps, up to 16, agree. (Up to 26 steps: a program in C++, see notes.md.)
  const P = 2n ** 61n - 1n, inv = (a) => { let r = 1n, e = P - 2n; for (; e; e >>= 1n, a = (a * a) % P) if (e & 1n) r = (r * a) % P; return r; }, l = (2n * inv(3n)) % P, m = (3n * inv(5n)) % P;
  let c = [[0n, 0]];
  for (let n = 1; n <= 16; n++) { c = c.flatMap(([v, t]) => [[(v * l) % P, t], [(v * m + 1n) % P, t + 1]]); assert.equal(new Set(c.map(([v, t]) => v * 32n + BigInt(t))).size, 2 ** n); }
}
// steps back
assert.deepEqual(X.run("bAAbbAAb", [0, 1]), [4, 1]), assert(id(X.matrix("AAAAbAAbbAAb", 1))), assert.equal(X.reduced("AAAAbAAbbAAb").length, 12);
assert.deepEqual(X.run("bAAbbAAb", [1, 0]), [1, 0]), assert.equal("bAAbbAAb", [..."bAAbbAAb"].reverse().join(""));
{ let p = [1, 0]; const l = [p]; for (const s of "bAAbbAAb") l.push((p = X.step(s, p))); assert.equal(l.join(" "), "1,0 1,1 0,1 -1,1 -1,0 -1,-1 0,-1 1,-1 1,0"); }
for (let x = -25; x <= 25; x++) for (let y = -25; y <= 25; y++) if (x || y) {
  const h = X.home([x, y]), [a, b] = h.end, d = X.gcd(x, y);
  assert([Math.abs(a), Math.abs(b)].every((v) => v === 0 || v === d)), assert.equal(h.way.length, h.word.length + 1);
  for (let i = 1; i < h.way.length; i++) assert(Math.abs(h.way[i][0]) + Math.abs(h.way[i][1]) < Math.abs(h.way[i - 1][0]) + Math.abs(h.way[i - 1][1]));
  if (x && y && Math.abs(x) !== Math.abs(y)) assert.equal([..."aAbB"].filter((s) => { const q = X.step(s, [x, y], 2); return Math.abs(q[0]) + Math.abs(q[1]) < Math.abs(x) + Math.abs(y); }).length, 1);
  assert.equal(`${h.end}` === "1,0", d === 1 && y % 2 === 0 && ((x % 4) + 4) % 4 === 1);
}
const free = (n) => (n ? free(n - 1).flatMap((w) => [..."aAbB"].filter((s) => !w || w.at(-1) === s || w.at(-1).toLowerCase() !== s.toLowerCase()).map((s) => w + s)) : [""]);
for (const m of [2, 2.5]) for (let n = 1; n <= 7; n++) for (const w of free(n)) assert(!id(X.matrix(w, m)));
assert.deepEqual(X.run("bAbA", [1, 1], 2), [1, 1]), assert.deepEqual([X.run("A", [1, 0], 2), X.run("bA", [1, 0], 2), X.run("AbA", [1, 0], 2)], [[1, 0], [1, 2], [-3, 2]]);
// the word
const C = (w) => [...w].reverse().map((s) => (s === s.toLowerCase() ? s.toUpperCase() : s.toLowerCase())).join("");
const c = "xyXY", d = "yXYx";
assert.equal(C(c), "yxYX"), assert.equal(C(d), "XyxY"), assert.equal(X.reduced(c + d + C(c) + C(d)), X.fool), assert.equal(X.fool.length, 14), assert.equal(X.reduced(X.fool), X.fool);
const still = ([p, q]) => (near(p[0], 1, 1e-6), near(p[1], 0, 1e-6), near(q[0], 0, 1e-6), near(q[1], 0, 1e-6));
const some = () => X.turnAbout(Math.random() * 7, 0.6 + Math.random(), [Math.random() * 4, Math.random() * 4]);
for (let t = 0; t < 200; t++) still(X.trail(X.fool, some(), some()).at(-1));
const ab = (w) => [...w].map((s) => ({ x: "a", X: "A", y: "b", Y: "B" })[s]).join("");
assert.notDeepEqual(X.run(ab(X.fool), [1, 0], 2), [1, 0]);
{ // turning over: maps of the plane as tables of numbers
  const mir = (t, u, v) => [[Math.cos(t), Math.sin(t), u], [Math.sin(t), -Math.cos(t), v], [0, 0, 1]], rot = (t, u, v) => [[Math.cos(t), -Math.sin(t), u], [Math.sin(t), Math.cos(t), v], [0, 0, 1]];
  const mul = (A, B) => A.map((r) => [0, 1, 2].map((j) => r.reduce((s, v, k) => s + v * B[k][j], 0))), inv = (A) => { const [[a, b, u], [c2, d2, v]] = A; return [[a, c2, -(a * u + c2 * v)], [b, d2, -(b * u + d2 * v)], [0, 0, 1]]; };
  const go = (w, x, y) => { const m = { x, y, X: inv(x), Y: inv(y) }; return [...w].reduce((M, s) => mul(M, m[s]), rot(0, 0, 0)); }, dist = (M) => Math.max(...M.flatMap((r, i) => r.map((v, j) => Math.abs(v - (i === j)))));
  const long = "xxyyXXXXYYxxyyxxYYXXXXyyxxYY";
  assert.equal(long, [...X.fool].map((s) => s + s).join("")), assert.equal(X.reduced(long), long);
  for (const [f, h] of [[mir, mir], [mir, rot], [rot, mir], [rot, rot]]) assert(dist(go(long, f(1, 2, 3), h(2.2, -1, 0.5))) < 1e-9);
  assert(dist(go(X.fool, mir(1, 2, 3), rot(2.2, -1, 0.5))) > 0.1);
}
{ // the old word with a mirroring
  const go = { x: ([u, v]) => [1 - v, 1 + u], X: ([u, v]) => [v - 1, 1 - u], y: ([u, v]) => [u, -v], Y: ([u, v]) => [u, -v] };
  assert.deepEqual([...X.fool].reverse().reduce((p, s) => go[s](p), [0, 0]).map((v) => v + 0), [8, 0]);
}
{ const D = (x) => x / 2, T = (x) => x / 2 + 1, D1 = (x) => 2 * x, T1 = (x) => 2 * (x - 1); for (const x of [0, 1, 5.5]) assert.equal(T(D1(T(D1(T1(D(x)))))), x); }
assert.equal([5, 4, 6, 3, 2, 1].reduce((a, b) => (a * b) / X.gcd(a, b)), 60);
// small worlds
const odd = Array.from({ length: 200 }, (_, i) => i).filter((p) => p > 2 && X.isPrime(p));
assert.equal(odd.filter((p) => p < 100).length, 24);
for (const p of X.worlds) for (const w of ["aaa", "abAB", "aaabaBBBAB", "a".repeat(15)]) assert.equal(X.fooled(w, p), X.places(p).every((q) => `${X.carry(w, q, p)}` === `${q}`));
assert(X.fooled("aaa", 3) && X.fooled("a".repeat(15), 3) && X.fooled("a".repeat(15), 5));
/** The length of a shortest word that fools all the given worlds. */
const least = (ps) => {
  let row = [[ps.flatMap(() => [1, 0, 0, 1]), ""]];
  const seen = new Set();
  for (let n = 1; ; n++) {
    const next = [];
    for (const [q, last] of row) for (const s of "aAbB") {
      if (last && X.opposite(last, s)) continue;
      const t = ps.flatMap((p, i) => [0, 2].flatMap((k) => X.carry(s, q.slice(4 * i + k, 4 * i + k + 2), p)));
      if (t.every((v, i) => v === [1, 0, 0, 1][i % 4])) return n;
      if (!seen.has(s + t)) (seen.add(s + t), next.push([t, s]));
    }
    row = next;
  }
};
assert.deepEqual([[3], [5], [7], [3, 5]].map(least), [3, 5, 6, 10]) // and 16 for 3, 5 and 7 together, once: see notes.md;
assert(X.fooled("aaabaBBBAB", 3) && X.fooled("aaabaBBBAB", 5) && !X.fooled("aaabaBBBAB", 7)), assert.equal(X.reduced("aaabaBBBAB").length, 10);
for (let n = 1; n <= 7; n++) for (const w of free(n)) { assert(Math.max(...X.matrix(w, 2).map(Math.abs)) <= 3 ** n); if (n < 7) assert(odd.filter((p) => X.fooled(w, p)).length <= n); }
assert.deepEqual([X.smallSays("aaa", 3), X.smallSays("aaa", 5), X.fooledSay("aaa")], ["All 9 places come back. The word fools the world with 3.", "5 of 25 places come back. The world with 5 notices this word.", "Of the worlds with 3, 5, 7 and 11 it fools: 3."]);
// rounds
for (const m of [0.3, 1, 1.7, 2.4]) { let p = [0.7, -1.1]; for (let i = 0; i < 5; i++) { const q = X.round(p, m); near(X.kept(p, m), X.kept(q, m), 1e-6); near(X.kept(p, m), ((2 + m) / 4) * (p[0] + p[1]) ** 2 + ((2 - m) / 4) * (p[0] - p[1]) ** 2, 1e-6); p = q; } }
for (let k = 3; k <= 30; k++) for (let j = 1; j < k; j++) if (2 * j !== k) assert(id(X.matrix("Ba".repeat(k), X.closing(k, j)), 1e-6));
near(X.closing(6), 1), near(X.closing(5), 1.1755, 1e-4), near(X.closing(5, 2), 1.9021, 1e-4), near(X.closing(10), (Math.sqrt(5) - 1) / 2), near(2 - X.closing(10) ** 2, (1 + Math.sqrt(5)) / 2), near(Math.cos(Math.PI / 5), (1 + Math.sqrt(5)) / 4);
assert(id(X.matrix("Baaaa".repeat(6), 0.5))), assert.equal("Baaaa".repeat(6).length, 30);
{ // the twin: histories as polynomials in the step, none of which is the empty one for sqrt 2 - 1
  const m = Math.SQRT2 - 1; for (let n = 1; n <= 8; n++) for (const w of free(n)) assert(!id(X.matrix(w, m), 1e-9)); }
near(-1 - Math.SQRT2, -2.414, 1e-3), near(-Math.sqrt(3) - 1, -2.73, 5e-3), near(-Math.sqrt(5) - 1, -3.23, 1e-2), near((-Math.sqrt(5) - 1) / 2, -1.61, 1e-2);
assert.deepEqual([1, 2, 0.5, 0.7].map(X.roundsSays).map((s) => s.slice(0, 20)), ["After 6 rounds the p", "The points run away ", "The points stay on a", X.roundsSays(0.7).slice(0, 20)]);
// the slider: each step of the buttons is a setting of the slider, also from the root of 2 less 1
assert.equal(X.nudge(Math.SQRT2 - 1, 1), 0.4145), assert.equal(X.nudge(Math.SQRT2 - 1, -1), 0.414), assert.equal(X.nudge(0.1, -1), 0.1), assert.equal(X.nudge(2.3, 1), 2.3);
for (let i = 0; i < 4400; i++) { const a = +(0.1 + i * 0.0005).toFixed(4), b = +(0.1 + (i + 1) * 0.0005).toFixed(4); assert.equal(X.nudge(a, 1), b), assert.equal(X.nudge(b, -1), a); }
assert.equal(X.nearest(0.1), null), assert.equal(X.nearest(0.1, 63).rounds, 63), assert.equal(X.nearest(0.389).rounds, 16);
assert.equal(X.nearest(1).rounds, 6), assert.equal(X.nearest(X.closing(5)).rounds, 5), assert.equal(X.nearest(1.176).rounds, 5);
for (const m of [2, 2.3]) { const s = X.walk(m, 12).map((p) => p.map(Math.abs)); s.forEach((p, i) => { assert(Math.abs(p[0] - p[1]) > 1 - 1e-9); if (i) assert(Math.max(...p) >= Math.max(...s[i - 1]) + 1 - 1e-9); }); }
{ let [p, q] = [1n, 7n]; const l = X.walk(0.5, 30); for (let n = 1; n <= 30; n++) { assert(p % 2n !== 0n), near(l[2 * n][0], Number(p) / (2 * 4 ** (n - 1)), 1e-6); [p, q] = [q, 7n * q - 16n * p]; } }
for (const n of [3, 4, 5]) assert(id(X.matrix(("B" + "a".repeat(n * n)).repeat(6), 1 / n), 1e-6));
// four more
{ let L = [[[1, 1, 1], ""]]; const seen = new Set(["1,1,1"]); for (let n = 1; n <= 7; n++) { L = L.flatMap(([p, w]) => [0, 1, 2].map((i) => [p.map((v, j) => (i === j ? p[0] + p[1] + p[2] : v)), i + w])); for (const [p] of L) { assert(!seen.has(`${p}`)); seen.add(`${p}`); } } }
{ const e = [[2n, 1n], [1n, 2n]]; assert.equal(key(X.machine("DTTD", ...e)), key(X.machine("TDDT", ...e))), assert.equal(key(X.machine("DT", ...e)), "1,1,2,1"), assert.equal(key(X.machine("TD", ...e)), "1,1,1,1"); }
console.log("All right.");
