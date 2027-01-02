// Tests the mathematics of the pieces, and by counting what the text says.
import * as X from "./math.js";
let bad = 0, seed = 7;
const ok = (what, yes) => yes || (bad++, console.log("WRONG:", what));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const u = () => ((seed = (seed * 48271) % 2147483647) / 2147483647), { range } = X;
const pairsOf = (n) => range(n).flatMap((i) => range(i).map((j) => [j, i]));
const key = (l) => l.map(([a, b]) => (a < b ? `${a}${b}` : `${b}${a}`)).sort().join();
const graphs = (n) => range(2 ** ((n * (n - 1)) / 2)).map((m) => pairsOf(n).filter((_, i) => (m >> i) & 1));

// The cubes
const picks = range(81).map((v) => range(4).map((k) => Math.floor(v / 3 ** k) % 3)), goods = picks.filter((p) => X.good(p.map((j, i) => X.CUBES[i][j])));
ok("three good choices", goods.length === 3);
const sol = goods.flatMap((a, i) => goods.slice(0, i).map((b) => [a, b])).filter(([a, b]) => a.every((v, k) => v !== b[k]));
ok("one solution", sol.length === 1 && sol[0].map((p) => p.join("")).sort().join() === "0102,1010"); ok("the third", goods.some((p) => p.join("") === "2002"));
for (const p of goods) { const t = X.turnThem(p.map((j, i) => X.CUBES[i][j])); ok("each colour once", new Set(t.map((x) => x[0])).size === 4 && new Set(t.map((x) => x[1])).size === 4 && t.every(([a, b], i) => [a, b].sort().join() === [...X.CUBES[i][p[i]]].sort().join())); }
ok("all colours on each cube", X.CUBES.every((c) => new Set(c.flat()).size === 4)); ok("towers", 24 ** 4 === 331776 && 3 * 24 ** 3 === 41472);

// The library: the truth fits; with one stay each nothing fits
ok("the truth fits", X.meetings(X.TRUTH).sort().join() === [...X.MET].sort().join());
const met = (a, b) => X.MET.includes(a < b ? `${a}${b}` : `${b}${a}`), holes = [];
for (const a of range(7)) for (const b of range(7)) for (const c of range(7)) for (const d of range(7)) if (new Set([a, b, c, d]).size === 4 && met(a, b) && met(b, c) && met(c, d) && met(d, a) && !met(a, c) && !met(b, d)) holes.push(new Set([a, b, c, d]));
ok("only Dora is in all rings", range(7).filter((v) => holes.every((h) => h.has(v))).join() === "3");
for (const r of [[0, 3, 1, 5], [3, 4, 5, 6], [0, 2, 6, 3]]) ok("told rings", r.every((v, i) => met(v, r[(i + 1) % 4])) && !met(r[0], r[2]) && !met(r[1], r[3]));

// Graphs of stretches: all with four and five points by random stretches against the theorem
const interval = (n) => { const all = new Set(); for (let t = 0; t < 30000; t++) { const s = range(n).map(() => { const a = u(), b = u(); return [Math.min(a, b), Math.max(a, b)]; }); all.add(X.canon(n, pairsOf(n).filter(([i, j]) => s[i][0] < s[j][1] && s[j][0] < s[i][1]))); } return all; };
{ const four = interval(4), all = new Set(graphs(4).map((g) => X.canon(4, g))); ok(`only the ring is missing: ${four.size} of ${all.size}`, all.size === 11 && four.size === 10 && !four.has(X.canon(4, [[0, 1], [1, 2], [2, 3], [3, 0]]))); }

// The tower
for (const n of [1, 2, 3, 4, 5]) {
  const P = X.positions(n), id = (p) => p.join(""), nb = new Map(P.map((p) => [id(p), [[0, 1], [0, 2], [1, 2]].map(([a, b]) => X.move(p, a, b)).filter(Boolean)]));
  ok("three moves", P.every((p) => nb.get(id(p)).length === (new Set(p).size === 1 ? 2 : 3)));
  const far = (from, allow = () => true) => { const d = new Map([[id(from), 0]]), q = [from]; for (const p of q) for (const r of nb.get(id(p))) if (!d.has(id(r)) && allow(p, r)) d.set(id(r), d.get(id(p)) + 1), q.push(r); return d; };
  const d = far(Array(n).fill(2)); ok("shortest", d.get("0".repeat(n)) === 2 ** n - 1); ok("to go", P.every((p) => X.toGo(p, 2) === d.get(id(p))));
  const step = (p, r) => { const k = p.findIndex((v, i) => v !== r[i]); return Math.abs(p[k] - r[k]) === 1; }, e = far(Array(n).fill(0), step); ok("one long path", e.get("2".repeat(n)) === 3 ** n - 1 && e.size === 3 ** n);
  const side = 1 / (2 ** n - 1); for (const p of P) for (const r of nb.get(id(p))) { const [a, b] = [X.onMap(p), X.onMap(r)]; near("lines are short", Math.hypot(a[0] - b[0], a[1] - b[1]), side, 1e-9); }
  ok("points differ", new Set(P.map((p) => X.onMap(p).map((v) => v.toFixed(6)).join())).size === 3 ** n);
}
near("five hundred thousand million years", (2 ** 64 - 1) / (365.25 * 86400), 5.85e11, 1e10);

// Lists of friends
{ const real = new Set(graphs(5).map((g) => range(5).map((v) => g.filter((l) => l.includes(v)).length).join(""))); for (const v of range(5 ** 5)) { const l = range(5).map((k) => Math.floor(v / 5 ** k) % 5), r = X.byGreed(l).lines; ok(`greed ${l}`, !!r === real.has(l.join(""))); if (r) ok("right numbers", range(5).every((x) => r.filter((e) => e.includes(x)).length === l[x])); } }
ok("no graph", X.byGreed([5, 5, 4, 3, 2, 1]).lines === null && X.byGreed([5, 5, 4, 3, 2, 1]).steps[1].join() === "4,3,2,1,0");
for (const g of graphs(5)) { const d = range(5).map((v) => g.filter((l) => l.includes(v)).length); ok("two equal", new Set(d).size < 5); if (d.every((v) => v)) ok("friends have more", g.reduce((s, [a, b]) => s + d[a] / d[b] + d[b] / d[a], 0) >= 2 * g.length - 1e-9); }
ok("coins", ((100 * 99) / 2) * 0.75 ** 98 < 1e-8);
// The graph of digits
const joined = (x, y) => x !== y && ((Math.max(x, y) >> Math.min(x, y)) & 1) === 1;
ok("joined to 5", [0, 2, 32, 37].every((x) => joined(x, 5)) && [1, 3, 4, 6, 31].every((x) => !joined(x, 5)));
for (let t = 0; t < 200; t++) { const A = range(8).filter(() => u() < 0.4), B = range(8).filter((b) => !A.includes(b)), y = 2 ** 8 + A.reduce((s, a) => s + 2 ** a, 0); ok("extension", A.every((a) => joined(a, y)) && !B.some((b) => joined(b, y))); }

// The cards: all graphs with three, four and five points
const connected = (n, l) => { const s = new Set([0]); for (let k = 0; k < n; k++) for (const [a, b] of l) if (s.has(a) || s.has(b)) s.add(a), s.add(b); return s.size === n; };
for (const n of [3, 4, 5]) {
  const seen = new Map();
  for (const g of graphs(n)) {
    const c = X.canon(n, g); if (seen.has(c)) continue;
    seen.set(c, X.deck(n, g).join("|"));
    ok("lines", range(n).reduce((s, v) => s + X.card(g, v).length, 0) === (n - 2) * g.length);
    const k = range(n).filter((v) => connected(n - 1, X.card(g, v))).length; ok("connected cards", connected(n, g) ? k >= 2 : k <= 1);
  }
  ok(`cards tell for ${n}`, new Set(seen.values()).size === seen.size);
}
ok("hidden graphs", X.HIDDEN.every((h) => new Set(h.flat()).size === 5));
// No symmetry
const symmetric = (n, g) => X.permutations(n).some((p) => p.some((v, i) => v !== i) && key(g.map(([a, b]) => [p[a], p[b]])) === key(g));
ok("six points", !symmetric(6, [[0, 1], [1, 2], [2, 3], [3, 4], [2, 5], [3, 5]]));
for (const n of [2, 3, 4, 5]) ok(`always symmetric with ${n}`, [...new Set(graphs(n).map((g) => X.canon(n, g)))].every((c) => symmetric(n, c ? c.split(",").map((s) => [...s].map(Number)) : [])));
// The points talk
for (const k of range(6)) for (const f of ["rings", "threes"]) { const [a, b] = X.talk(X.PAIRS[f], k); ok("no difference", new Set([...a, ...b]).size === 1); }
for (const f of ["trees", "paths"]) { const [a, b] = X.talk(X.PAIRS[f], 4); ok(`a difference in ${f}`, a.sort().join() !== b.sort().join()); }
// Dominoes, four people
ok("28", pairsOf(7).length + 7 === 28);
for (const g of graphs(5)) { const four = range(5).map((v) => range(5).filter((x) => x !== v)).every((q) => q.some((x) => !g.some((l) => l.includes(x) && l.every((y) => q.includes(y))))); if (four) ok("at most three", new Set(g.flat()).size <= 3); }
if (bad) throw new Error(`${bad} wrong in graph-means`);
console.log("graph-means: the numbers hold");
