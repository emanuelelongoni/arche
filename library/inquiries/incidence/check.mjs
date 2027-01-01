// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const pick = (n, k) => { const s = new Set(); while (s.size < k) s.add(int(n)); return [...s]; };
const triples = (names) => { const o = []; for (let i = 0; i < names.length; i++) for (let j = i + 1; j < names.length; j++) for (let k = j + 1; k < names.length; k++) o.push([names[i], names[j], names[k]]); return o; };
const three = (pts) => X.linesOf(pts).filter((l) => l.length === 3).length;

// coins: the most that is said can be laid on the table of the piece, and no piece opens on it
for (const n of [7, 8, 9]) {
  assert.equal(three(X.laid[n]), X.most[n]);
  assert(X.laid[n].every(([x, y]) => x <= X.table[0] && y <= X.table[1]));
  assert(three(X.starts[n]) < X.most[n] - 2);
  assert.equal(new Set(X.starts[n].map(String)).size, n);
}
// the rule: systems with 7, 8 and 12 rows are found by a search that stops at the bound, and the bound is a count
const best = (n) => {
  const all = triples(X.range(n)).map((t) => t.reduce((m, x) => m | (1 << x), 0)), bits = (x) => x.toString(2).replace(/0/g, "").length;
  let top = 0;
  const go = (from, rows) => {
    if (rows.length > top) top = rows.length;
    if (top === X.allowed[n]) return;
    for (let i = from; i < all.length; i++) if (rows.every((r) => bits(r & all[i]) < 2)) go(i + 1, [...rows, all[i]]);
  };
  go(0, []);
  return top;
};
assert.deepEqual([7, 8, 9].map(best), [7, 8, 12]);
assert.deepEqual([7, 8, 9].map((n) => Math.floor((n * Math.floor((n - 1) / 2)) / 3)), [7, 8, 12]);
const seven = [[1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 7], [5, 6, 1], [6, 7, 2], [7, 1, 3]];
seven.forEach((r, i) => assert.equal(X.clash(seven.slice(0, i), r), null));
const octo = X.rows8.map((r) => [...r]);
octo.forEach((r, i) => assert.equal(X.clash(octo.slice(0, i), r), null));
assert.equal(X.pairsLeft(8, octo), 4);
// eight arrows modulo p: seven determinants are always 0, the eighth exactly if u² − u + 1 = 0, and then there are eight different coins with these rows and no other
for (const p of [2, 3, 5, 7, 11, 13, 17, 19]) {
  let good = 0;
  for (let u = 0; u < p; u++) {
    for (const r of X.rows8.slice(0, 7)) assert(X.holds(p, u, r));
    assert.equal(X.holds(p, u, "B45"), X.value(p, u) === 0);
    // pairs of names with the same point: two for u = 0 and u = 1, else none
    if (p > 2) {
      const e = X.eight(p, u), same = (a, b) => [[0, 1], [0, 2], [1, 2]].every(([i, j]) => (a[i] * b[j] - a[j] * b[i]) % p === 0);
      assert.equal(X.names8.flatMap((a, i) => X.names8.slice(0, i).filter((b) => same(e[a], e[b]))).length, X.fallen(u) ? 2 : 0);
    }
    if (X.value(p, u)) continue;
    good++;
    const e = X.eight(p, u), in3 = triples(X.names8).filter((t) => X.detp(...t.map((x) => e[x]), p) === 0).map((t) => t.sort().join(""));
    assert.deepEqual(in3.sort(), X.rows8.map((r) => [...r].sort().join("")).sort());
    const c = X.chart(p, u);
    assert.equal(new Set(c.map(String)).size, 8);
    for (const r of X.rows8) {
      const [a, b, d] = [...r].map((x) => c[X.names8.indexOf(x)]);
      assert(X.wholeLine(a, b, p).some((q) => String(q) === String(d)));
    }
  }
  assert.equal(good > 0, [3, 7, 13, 19].includes(p));
}
assert.equal(X.value(5, 2) !== 0, true);
// Pappus with the arrows of the text
for (let i = 0; i < 200; i++) {
  const c = int(19) - 9, d = int(19) - 9, L = [1, d + c - d * c, d], M = [1, c, c * d], N = [0, 1, 1];
  const det = (a, b, e) => a[0] * (b[1] * e[2] - b[2] * e[1]) - a[1] * (b[0] * e[2] - b[2] * e[0]) + a[2] * (b[0] * e[1] - b[1] * e[0]);
  assert(det(L, M, N) === 0);
  assert(det([1, c, 0], [0, 0, 1], M) === 0);
  assert(det([1, 0, 0], [1, 1, d], M) === 0);
  assert(det([0, 1, 0], [1, 1, d], L) === 0);
  assert(det([1, 1, 1], [1, c, 0], L) === 0);
}
// lines and fields: the six rows, Melchior, and corners of the fields
const xs6 = X.crossings(X.sixRows);
assert.deepEqual(X.tally(xs6), { 2: 3, 3: 6 });
assert(xs6.every((x) => Math.abs(x.at[0]) < 11.5 && Math.abs(x.at[1]) < 7.5));
assert.notDeepEqual(X.tally(X.crossings(X.lineStarts)), { 2: 3, 3: 6 });
const cells = (ls) => {
  // the pieces, counted by the different lists of signs on a small circle around each crossing. In these two pictures every piece has a corner
  const f = ls.map(([[a, b], [c, d]]) => (x, y) => (d - b) * (x - a) - (c - a) * (y - b)), seen = new Set(), look = (x, y) => seen.add(f.map((g) => (g(x, y) > 0 ? 1 : 0)).join(""));
  for (const x of X.crossings(ls)) for (let k = 0; k < 720; k++) look(x.at[0] + 1e-4 * Math.cos((k + 0.5) * Math.PI / 360), x.at[1] + 1e-4 * Math.sin((k + 0.5) * Math.PI / 360));
  return seen.size;
};
for (const ls of [X.sixRows, X.lineStarts]) assert.equal(cells(ls), X.pieceCount(7, X.crossings(ls)));
let tried = 0;
for (let i = 0; i < 4000; i++) {
  const n = 3 + int(7), pts = [], as = pick(24, n);
  as.forEach((a) => pts.push([a % 12, int(7)]));
  if (new Set(pts.map((p) => p[0])).size < n) continue;
  const ls = X.linesOf(pts), t = {};
  ls.forEach((l) => (t[l.length] = (t[l.length] ?? 0) + 1));
  if (ls.length === 1) continue;
  tried++;
  let s = 0;
  for (const k in t) if (k > 3) s += (k - 3) * t[k];
  assert((t[2] ?? 0) >= 3 + s);
  // two colours
  const col = pts.map(() => int(2));
  assert(ls.some((l) => l.every((j) => col[j] === col[l[0]])));
  // the same lines on the second sheet
  const dual = pts.map(([a, b]) => [[0, -b], [1, a - b]]), xs = X.crossings(dual);
  assert.deepEqual(X.tally(xs), t);
}
assert.equal(tried, 1807);
// corners of all fields: endless ones in opposite pairs have at least three together
for (const ls of [X.sixRows, X.lineStarts]) {
  const xs = X.crossings(ls), e = X.endless(ls), sums = e.map((s) => X.corners(ls, xs, s) + X.corners(ls, xs, s.map((v) => -v)));
  assert.equal(new Set(e.map(String)).size, ls.length);
  assert(sums.every((s) => s >= 3));
  const all = new Set();
  for (const x of xs) for (let k = 0; k < 720; k++) {
    const p = [x.at[0] + 1e-4 * Math.cos(((k + 0.5) * Math.PI) / 360), x.at[1] + 1e-4 * Math.sin(((k + 0.5) * Math.PI) / 360)];
    all.add(X.shores(ls, p).join());
  }
  const every = [...all].map((s) => X.corners(ls, xs, s.split(",").map(Number)));
  assert.equal(every.reduce((a, b) => a + b, 0), xs.reduce((a, x) => a + 2 * x.on.length, 0));
}
// eight of the nine coins with ten rows
{
  const rows = X.linesOf(X.laid[9]).filter((l) => l.length === 3), i = X.range(9).find((k) => rows.filter((l) => l.includes(k)).length === 3);
  assert.equal(three(X.laid[9].filter((_, k) => k !== i)), 7);
}
// the painted planes
const wins = (n) => X.range(2 ** n).map((m) => X.range(n).map((i) => (m >> i) & 1)).filter((c) => !X.single(n, c).length);
assert.equal(wins(7).length, 0);
const w13 = wins(13);
assert.deepEqual([...new Set(w13.map((c) => c.filter(Boolean).length))].sort(), [6, 7]);
assert(!X.single(13, X.range(13).map((i) => +[0, 1, 2, 3, 8, 10].includes(i))).length);
for (const n of [7, 13]) {
  assert(X.single(n, X.paintStart[n]).length > 0);
  const met = X.planeLines(n);
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) assert.equal(met.filter((l) => l.includes(i) && l.includes(j)).length, 1);
}
// broken lines: the line computed for two points contains both; Pappus holds with straight ones only
for (let i = 0; i < 3000; i++) {
  const a = [int(21) - 10, int(15) - 7], b = [int(21) - 10, int(15) - 7];
  if (a[0] === b[0]) continue;
  const l = X.through(a, b, true);
  for (const p of [a, b]) assert(Math.abs(X.height(l, p[0]) - p[1]) < 1e-9);
  const xs = [pick(21, 3), pick(21, 3)].map((r) => r.map((x) => x - 10).sort((x, y) => x - y)), m = X.miss(xs, false);
  if (m) assert(m.on, JSON.stringify(xs));
  // the decision with fractions and the rounded distance agree where the crossings are not far away, with coins on half steps
  for (const bent of [false, true]) {
    const half = xs.map((r) => r.map((x) => x / 2)), h = X.miss(half, bent), { last } = X.pappus(half, bent);
    assert.equal(h === null, last.some((p) => !p));
    if (h && last.every((p) => Math.hypot(...p) < 100)) assert.equal(h.on, X.away(h.ln, last[1]) < 1e-8, JSON.stringify([half, bent]));
  }
}
assert(Math.abs(X.miss(X.bentStart, false).gap) < 1e-9);
assert(Math.abs(X.miss(X.bentStart, true).gap) > 0.5);
// crossings that are thousands of steps away: rounding alone would report a miss here
assert.equal(X.miss([[10, 6.5, 8.5], [-9, -3, -6.5]], true).on, true);
assert.equal(X.bentWords([[10, 6.5, 8.5], [-9, -3, -6.5]], true), "For these positions the ninth row is there with broken lines, too. Not all of the three crossings lie in the picture.");
// the distance to a broken line, compared with many points of it; and nine rows although all six lines are broken between the coins
for (const xs of [X.bentStart, [[-7, 0, 2], [-4, 0, 8]], [[-9, 0, 5], [-8, 1, 7]]]) {
  const { ln, gap } = X.miss(xs, true), [x, y] = X.pappus(xs, true).last[1];
  let near = Infinity;
  for (let s = x - 6; s < x + 6; s += 1e-4) near = Math.min(near, Math.hypot(s - x, X.height(ln, s) - y));
  assert(Math.abs(near - gap) < 1e-3);
}
assert(Math.abs(X.miss([[-7, 0, 2], [-4, 0, 8]], true).gap - 0.46) < 0.005);
assert(Math.abs(X.miss([[3, 4, 5], [-9, -8, -1]], true).gap) < 1e-9);
{
  // each two of the nine broken lines cross, and just once
  const all = [...X.longLines.map((l) => ({ ...l, bent: true })), ...X.pappus(X.bentStart, true).over.flat(), X.miss(X.bentStart, true).ln];
  all.forEach((g, i) => all.slice(0, i).forEach((h) => {
    if (g.v !== undefined || h.v !== undefined) return assert(!(g.v !== undefined && h.v !== undefined));
    let c = 0, old = null;
    for (let x = -400.037; x < 400; x += 0.05) { const s = Math.sign(X.height(g, x) - X.height(h, x)); if (old !== null && s !== old) c++; old = s; }
    assert.equal(c, 1);
  }));
}
// how the pairs are shared
for (const p of X.sizes) for (const [w] of X.ways) assert(Math.abs(X.shares(w, p).reduce((s, x) => s + x.share, 0) - 1) < 1e-12);
for (const p of [2, 3, 5, 7]) {
  const pts = X.range(p * p).map((i) => [i % p, Math.floor(i / p)]), set = new Set();
  for (const a of pts) for (const b of pts) if (String(a) !== String(b)) set.add(X.wholeLine(a, b, p).map(String).sort().join(";"));
  assert.equal(set.size, p * p + p);
}
assert.equal((100 * 99) / 2, 4950);
assert.equal(512 * 8, 4096);
assert.equal(2 * 8192 + 64, 16448);
// hitting every line modulo 5
assert.equal(X.boardLines.length, 30);
assert.equal(new Set(X.boardLines.map((l) => l.map(String).sort().join(";"))).size, 30);
{
  const masks = X.boardLines.map((l) => l.reduce((m, [x, y]) => m | (1 << (5 * y + x)), 0));
  // a smallest set, by branching on the first line that is not hit
  const can = (left, m) => { const l = masks.find((k) => !(k & m)); if (l === undefined) return true; if (!left) return false; for (let i = 0; i < 25; i++) if ((l >> i) & 1 && can(left - 1, m | (1 << i))) return true; return false; };
  // two marks may be put on 0 and 1: every set with 8 points that hits all lines has two points, and these can be moved there
  assert(!can(6, 1 | 2));
  assert(can(7, 1 | 2));
}
// four triangles among the fields of four and more lines in general position: the sum of 4 − k is 4
{
  const ls = X.lineStarts.slice(0, 4), xs = X.crossings(ls);
  assert.equal(xs.length, 6);
  assert.equal(4 * (1 + 6) - 4 * 6, 4);
}
console.log("incidence: numbers right");
