// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const key = JSON.stringify, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), stays = (p) => p.filter((v, i) => v === i).length;
// the cube
const G = X.group(Object.values(X.turns), X.times, key, X.still);
assert.equal(G.length, 24);
const count = Object.fromEntries(Object.entries(X.pictures).map(([k, t]) => [k, t.length]));
assert.deepEqual(count, { axes: 3, diagonals: 4, faces: 6, corners: 8, edges: 12, short: 12 });
for (const [k, t] of Object.entries(X.pictures)) {
  assert(G.every((g) => new Set(X.goes(t, g)).size === t.length && !X.goes(t, g).includes(-1)));
  assert.equal(G.filter((g) => stays(X.goes(t, g)) === t.length).length, k === "axes" ? 4 : 1);
  assert.equal(G.filter((g) => X.goes(t, g)[0] === 0).length, 24 / t.length);
}
assert.deepEqual([stays(X.goes(X.pictures.edges, X.turns.half)), stays(X.goes(X.pictures.short, X.turns.half))], [0, 4]);
assert.deepEqual([stays(X.goes(X.pictures.corners, X.turns.edge)), stays(X.goes(X.pictures.diagonals, X.turns.edge))], [0, 2]);
// the numbers on the cube: no two of them cover each other, and each covers its own place
for (const [k, t] of Object.entries(X.pictures)) {
  const real = t.flat().filter((p) => k !== "short" || p.includes(1)).map((p) => X.flat(p.map((v) => v * (k === "diagonals" || k === "axes" ? 1.12 : 1)), [320, 216], 112)), at = X.apart(real);
  at.forEach((p, i) => { assert(Math.hypot(p[0] - real[i][0], p[1] - real[i][1]) < 19, `${k} ${i} ${p} ${real[i]}`), assert(p[0] > 20 && p[0] < 620 && p[1] > 20 && p[1] < 410, `${k} ${p}`); at.forEach((q, j) => assert(i === j || Math.hypot(p[0] - q[0], p[1] - q[1]) > 39, k)); });
}
// clocks: the least number of teeth, by trying all sets of wheels
const parts = (n, most = n) => (n === 0 ? [[]] : Array.from({ length: Math.min(n, most) }, (_, i) => i + 1).flatMap((a) => parts(n - a, a).map((r) => [a, ...r])));
for (let m = 2; m <= 60; m++) if (X.teeth(m) <= 24) { let t = 1; while (!parts(t).some((l) => X.lcm(l) === m)) t++; assert.equal(t, X.teeth(m)); }
assert.deepEqual([12, 30, 60].map(X.teeth), [7, 10, 12]);
// quaternions: every subgroup with more than one element contains -1; the powers 1, 1, 4, 1, 1, 10
{ const c = [1, 3, 6]; assert.deepEqual([1, 2, 3, 4, 5, 6].map((k) => c.reduce((s, d) => s + (k % d ? 0 : d), 0)), [1, 1, 4, 1, 1, 10]); }
// the brick
for (const w of ["faces", "other"]) { const { x, y, z } = X.brick; assert.deepEqual([x, y, z].map((t) => stays(t[w])), [2, 2, 2]); assert.deepEqual(x[w].map((_, i) => x[w][y[w][i]]), z[w]); }
{ // and it is the brick that the text describes
  const face = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]].map((p) => [p]), T = { x: [1, -1, -1], y: [-1, 1, -1], z: [-1, -1, 1] }, diag = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]].map((p) => [p, p.map((v) => -v)]);
  for (const [k, d] of Object.entries(T)) { const M = d.map((v, i) => d.map((_, j) => (i === j ? v : 0))); assert.deepEqual(X.goes(face, M), X.brick[k].faces); assert.deepEqual(X.goes(diag, M), X.brick[k].other.slice(0, 4)); } }
// seven people
const C = X.committees.map((c) => c.join()), all = (l) => (l.length ? l.flatMap((x, i) => all([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])) : [[]]);
for (let i = 1; i < 8; i++) for (let j = 1; j < i; j++) assert.equal(X.committees.filter((c) => c.includes(i) && c.includes(j)).length, 1);
const image = (p) => X.committees.map((c) => C.indexOf(c.map((i) => p[i - 1]).sort().join())), R = all([1, 2, 3, 4, 5, 6, 7]).filter((p) => !image(p).includes(-1));
assert.equal(R.length, 168);
for (const p of R) assert.equal(p.filter((v, i) => v === i + 1).length, stays(image(p)));
assert.equal(new Set(R.map((p) => [p[0], p[1]].join())).size, 42);
for (let t = 0; t < 50; t++) { const x = Array.from({ length: 7 }, () => Math.floor(Math.random() * 9)); X.secrets(X.sums(x)).forEach((v, i) => near(v, x[i])); }
// the drums: the left one moves people, the right one committees
for (const s of "abc") { const p = [0, 1, 2, 3, 4, 5, 6].map((i) => X.step(0, s, i) + 1); assert.deepEqual(image(p), [0, 1, 2, 3, 4, 5, 6].map((i) => X.step(1, s, i))); }
const pair = (d, s) => [0, 1, 2, 3, 4, 5, 6].flatMap((i) => (X.step(d, s, i) > i ? [`${i + 1}${X.step(d, s, i) + 1}`] : [])).join();
assert.deepEqual([..."abc"].map((s) => pair(0, s)), ["23,67", "13,57", "14,27"]); assert.deepEqual([..."abc"].map((s) => pair(1, s)), ["13,57", "23,67", "16,34"]);
for (const d of [0, 1]) for (const s of "abc") for (let i = 0; i < 7; i++) { const j = X.step(d, s, i); assert(j === i || X.colours[d][i] === -X.colours[d][j]); }
{ const W = X.group([..."abc"].map((s) => [0, 1, 2, 3, 4, 5, 6].map((i) => X.step(0, s, i))), (g, x) => x.map((v) => g[v]), key, [0, 1, 2, 3, 4, 5, 6]); assert.equal(W.length, 168); }
// the tones: calculated for each drum from its own shape, and the mixture is a tone of the right drum
const n = 6, L = X.tones(0, n, 100), Rr = X.tones(1, n, 100);
assert.equal(L.length, 100); L.forEach((l, i) => near(l.tone, Rr[i].tone, 1e-8));
{ const pts = X.inside(1, n); for (const l of L.slice(0, 12)) { const v = X.mixed(X.folded(0, n, l.height)), h = new Map();
  X.drums[1].forEach(([r, p, q], k) => { for (let a = 0; a <= n; a++) for (let b = 0; a + b <= n; b++) { const at = [0, 1].map((e) => r[e] * n + (p[e] - r[e]) * a + (q[e] - r[e]) * b).join(), x = v[k](a, b); if (h.has(at)) near(h.get(at), x, 1e-7); h.set(at, x); } });
  for (const [k, x] of h) if (!pts.includes(k)) near(x, 0, 1e-7);
  let big = 0; for (const k of pts) { const [x, y] = k.split(",").map(Number), f = (u, w) => h.get(`${x + u},${y + w}`) ?? 0; big = Math.max(big, Math.abs(h.get(k))); near((4 * h.get(k) - f(1, 0) - f(-1, 0) - f(0, 1) - f(0, -1)) * n * n, l.tone * h.get(k), 1e-6); } assert(big > 0.01); } }
const far = (d) => Math.max(...X.drums[d].flat().flatMap((p) => X.drums[d].flat().map((q) => (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2)));
assert.deepEqual([far(0), far(1)], [10, 13]);
// three squares, forgotten half turns: 128 elements, no subgroup without z has more than 8, and 16 things are enough
{ // an element of the motions of a square is r^i m^j; the three squares, then the parity of the half turns
  const mul = ([i, a], [j, b]) => [(i + (a ? 4 - j : j)) % 4, a ^ b], big = (x, y) => x.map((v, k) => mul(v, y[k]));
  const norm = (x) => { const h = x.reduce((s, v) => s + (v[0] >> 1), 0) & 1, y = x.map(([i, a]) => [i & 1, a]); y[0][0] += 2 * h; return y; }, m = (x, y) => norm(big(x, y)), e = [[0, 0], [0, 0], [0, 0]];
  const gens = [0, 1, 2].flatMap((k) => [[1, 0], [0, 1]].map((g) => norm(e.map((v, i) => (i === k ? g : v))))), Q = X.group(gens, m, key, e), z = [[2, 0], [0, 0], [0, 0]];
  assert.equal(Q.length, 128); const zs = key(z);
  assert(Q.every((a) => [key(e), zs].includes(key(m(a, a))))); assert.equal(Q.filter((a) => Q.every((b) => key(m(a, b)) === key(m(b, a)))).length, 2);
// subgroups without z, by the numbers of the elements in a table of products
  const at = new Map(Q.map((x, i) => [key(x), i])), M = Q.map((x) => Q.map((y) => at.get(key(m(x, y))))), one = at.get(key(e)), Z = at.get(zs), seen = new Set(); let most = 0;
  const grow = (H) => { const name = [...H].sort((x, y) => x - y).join(); if (seen.has(name)) return; seen.add(name); most = Math.max(most, H.length);
    for (let g = 0; g < 128; g++) if (!H.includes(g)) { const N = new Set(H), todo = [g]; while (todo.length && !N.has(Z)) { const x = todo.pop(); if (N.has(x)) continue; N.add(x); for (const h of [...N]) todo.push(M[x][h], M[h][x]); } if (!N.has(Z)) grow([...N]); } };
  grow([one]); assert.equal(most, 8); }
// four pictures of the renamings as cosets: 7, 14, 42, 56 things; the two mixtures with 70 things
{ const id = [0, 1, 2, 3, 4, 5, 6], mul = (g, x) => x.map((v) => g[v]), R = X.group([..."abc"].map((s) => id.map((i) => X.step(0, s, i))), mul, key, id), inv = (g) => id.map((i) => g.indexOf(i));
  const order = (g) => { let n = 1, x = g; while (key(x) !== key(id)) (x = mul(g, x)), n++; return n; }, gen = (g) => X.group(g, mul, key, id), of = (n) => R.filter((g) => order(g) === n);
  const twelve = (() => { for (const g of of(3)) for (const h of of(2)) { const H = gen([g, h]); if (H.length === 12) return H; } })();
  const keepers = { A: R.filter((g) => g[0] === 0), B: twelve, C: gen([of(4)[0]]), D: gen([of(3)[0]]) }, table = {};
  for (const [name, H] of Object.entries(keepers)) { const has = new Set(H.map(key)), stays = (g) => R.filter((x) => has.has(key(mul(inv(x), mul(g, x))))).length / H.length; table[name] = [1, 2, 3, 4, 7].map((n) => { const v = new Set(of(n).map(stays)); assert.equal(v.size, 1); return [...v][0]; }); }
  assert.deepEqual(table, { A: [7, 3, 1, 1, 0], B: [14, 2, 2, 0, 0], C: [42, 2, 0, 2, 0], D: [56, 0, 2, 0, 0] });
  assert.deepEqual(table.D.map((v, i) => v + 2 * table.A[i]), table.C.map((v, i) => v + 2 * table.B[i]));
  { const [a, b, c] = [..."abc"].map((s) => id.map((i) => X.step(0, s, i))); assert.deepEqual([mul(b, a), mul(c, a), mul(c, mul(b, a))].map(order), [3, 4, 7]); }
  assert.equal(keepers.A.length, 24); assert(X.committees.every((c) => keepers.A.some((g) => !c.every((i) => c.includes(g[i - 1] + 1))))); }
{ // fewer than seven things in one piece: all subgroups of S_n, and in one transitive G of each conjugacy class the subgroups K of index n with the fingerprint of a keeper
  // an element of the class C leaves n |K ∩ C| / |C| cosets of K alone (the reason is in notes.md), so `print` compares fingerprints by the numbers |K ∩ C|
  const every = (l) => (l.length ? l.flatMap((x, i) => every([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])) : [[]]), found = [];
  for (let n = 1; n <= 6; n++) {
    const P = every(Array.from({ length: n }, (_, i) => i)), at = new Map(P.map((p, i) => [p.join(), i])), M = P.map((p) => Int16Array.from(P, (q) => at.get(q.map((v) => p[v]).join()))), one = 0, back = P.map((_, i) => M[i].indexOf(one));
    const span = (gens) => { const has = new Uint8Array(P.length), list = [one]; has[one] = 1; for (const x of list) for (const g of gens) { const y = M[x][g]; if (!has[y]) (has[y] = 1), list.push(y); } return { has, list: list.sort((a, b) => a - b), gens }; };
    // one element for each subgroup that consists of the powers of a single element
    const single = [...new Map(P.map((_, g) => { const H = span([g]); return [H.list.join(), g]; })).values()], all = new Map(), todo = [span([])];
    all.set(todo[0].list.join(), todo[0]);
    for (const H of todo) for (const g of single) if (!H.has[g]) { const N = span([...H.gens, g]); if (all.has(N.list.join())) continue; todo.push(N); // one of each kind up to gHg^-1 is enough to go on
      for (let x = 0; x < P.length; x++) { const C = span(N.gens.map((y) => M[M[x][y]][back[x]])), k = C.list.join(); if (!all.has(k)) all.set(k, C); } }
    const moves = (G) => new Set(G.list.map((g) => P[g][0])).size === n; found.push([...all.values()].filter(moves).length);
    for (const G of todo.filter(moves)) {
      const kind = new Int16Array(P.length).fill(-1); let kinds = 0; for (const x of G.list) if (kind[x] < 0) { for (const g of G.list) kind[M[M[g][x]][back[g]]] = kinds; kinds++; }
      const print = (l) => { const c = Array(kinds).fill(0); for (const x of l) c[kind[x]]++; return c.join(); }, keeper = G.list.filter((g) => P[g][0] === 0), want = print(keeper);
      for (const K of all.values()) if (K.list.length * n === G.list.length && K.list.every((x) => G.has[x]) && print(K.list) === want) assert(G.list.some((g) => keeper.every((x) => K.has[M[M[g][x]][back[g]]])));
    }
  }
  assert.deepEqual(found, [1, 1, 2, 9, 20, 279]); }
console.log("larger-specimens: all numbers agree");
