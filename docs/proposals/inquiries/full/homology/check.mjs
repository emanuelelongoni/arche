// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);

// the sheet: pressing keeps the holes about which a round goes; the rounds of a sheet with two holes are four
for (let k = 0; k < 200; k++) {
  let s = X.loop(1, 1, 8, 5);
  for (let i = 0; i < 30; i++) {
    const x = int(9), y = int(6);
    if (X.sheet.holes.includes(`${x} ${y}`)) continue;
    s = X.add(s, X.rimOf(x, y));
    assert.deepEqual(X.about(s), [true, true]);
  }
}
{
  const { w, h, holes } = X.sheet, id = (x, y) => x + (w + 1) * y, names = [], edges = [], faces = [];
  for (let y = 0; y <= h; y++) for (let x = 0; x <= w; x++) {
    if (x < w) names.push(`h ${x} ${y}`), edges.push([id(x, y), id(x + 1, y)]);
    if (y < h) names.push(`v ${x} ${y}`), edges.push([id(x, y), id(x, y + 1)]);
  }
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (!holes.includes(`${x} ${y}`)) faces.push(X.rimOf(x, y).map((e) => names.indexOf(e)));
  assert.deepEqual(X.account((w + 1) * (h + 1), edges, faces), { p: 1, h: 2, c: 0 });
}

// the account: each piece changes one entry, in any order
const want = { ball: { p: 1, h: 0, c: 1 }, torus: { p: 1, h: 2, c: 1 }, klein: { p: 1, h: 2, c: 1 } };
for (const k in X.nets) for (let run = 0; run < 25; run++) {
  const { V, edges, faces, draw } = X.nets[k], E = [], F = [];
  assert.equal(draw.edges.length, edges.length);
  let a = X.account(V, E, F);
  while (E.length < edges.length || F.length < faces.length) {
    const e = edges.map((_, i) => i).filter((i) => !E.includes(i)), f = faces.map((_, i) => i).filter((i) => !F.includes(i) && faces[i].every((x) => E.includes(x)));
    const n = int(e.length + f.length), isEdge = n < e.length;
    isEdge ? E.push(e[n]) : F.push(f[n - e.length]);
    const b = X.account(V, E.map((i) => edges[i]), F.map((i) => faces[i].map((x) => E.indexOf(x))));
    const d = [b.p - a.p, b.h - a.h, b.c - a.c].join();
    assert((isEdge ? ["-1,0,0", "0,1,0"] : ["0,-1,0", "0,0,1"]).includes(d), d);
    assert.equal(V - E.length + F.length, b.p - b.h + b.c);
    a = b;
  }
  assert.deepEqual(a, want[k]);
}

// the sensors: a triangle is watched, a yes is right, and four sensors in a square show that a no is not
for (let k = 0; k < 3000; k++) {
  const T = [0, 1, 2].map(() => [rnd() * 1.8, rnd() * 1.8]);
  if (T.some((p, i) => X.dist(p, T[(i + 1) % 3]) > X.HEAR)) continue;
  const a = rnd(), b = rnd() * (1 - a), P = [0, 1].map((i) => a * T[0][i] + b * T[1][i] + (1 - a - b) * T[2][i]);
  assert(Math.min(...T.map((p) => X.dist(p, P))) <= 1 + 1e-9);
}
X.fence.forEach((p, i) => assert(X.dist(p, X.fence[(i + 1) % X.fence.length]) <= X.HEAR));
const seen = { yes: 0, no: 0, warn: 0 };
for (let k = 0; k < 220; k++) {
  const share = rnd(), pts = [...X.fence, ...X.inner.filter(() => k === 0 || rnd() < share)], { patch } = X.watch(pts, X.fence.length), gap = X.unwatched(pts, X.fence, 0.08);
  if (patch) {
    assert.equal(gap, null);
    const n = new Map();
    for (const [a, b, c] of patch) for (const e of [[a, b], [b, c], [a, c]]) n.set(e.join(), (n.get(e.join()) ?? 0) + 1);
    assert.equal([...n.values()].filter((x) => x % 2).length, X.fence.length);
  }
  seen[patch ? "yes" : gap ? "no" : "warn"]++;
  if (k === 0) assert(patch);
}
assert(seen.yes && seen.no, JSON.stringify(seen));
{
  const sq = [[0, 0], [1.3, 0], [1.3, 1.3], [0, 1.3]];
  assert.equal(X.watch(sq, 4).patch, null), assert.equal(X.unwatched(sq, sq, 0.02), null);
  close(1.3 * Math.SQRT2, 1.838, 1e-3), close(0.65 * Math.SQRT2, 0.919, 1e-3);
}

// results: three teams, and any four
{
  const { heights: h, round } = X.split(3, [[0, 1], [1, 2], [2, 0]], [3, 2, 1]);
  round.forEach((r) => close(r, 2)), close(h[0] - h[1], 1), close(h[1], h[2]);
}
const four = [[0, 1], [1, 2], [2, 0], [0, 3], [3, 1], [2, 3]];
for (let k = 0; k < 200; k++) {
  const v = four.map(() => int(13) - 6), { heights: h, round } = X.split(4, four, v);
  four.forEach(([a, b], i) => close(v[i], h[a] - h[b] + round[i]));
  for (let c = 0; c < 4; c++) close(four.reduce((s, [a, b], i) => s + (a === c ? round[i] : b === c ? -round[i] : 0), 0), 0);
}
X.split(4, four, [1, 2, -3, 4, -3, 1]).round.forEach((r) => close(r, 0));
X.split(4, four, [2, 2, 2, 0, 0, 0]).heights.forEach((r) => close(r, 0));

// dimensions with fractions
const rank = (M) => {
  M = M.map((r) => [...r]);
  let n = 0;
  for (let c = 0; c < (M[0]?.length ?? 0); c++) {
    const p = M.findIndex((r, i) => i >= n && Math.abs(r[c]) > 1e-9);
    if (p < 0) continue;
    [M[n], M[p]] = [M[p], M[n]];
    M.forEach((r, i) => { if (i !== n) { const f = r[c] / M[n][c]; if (f) M[i] = r.map((v, k) => v - f * M[n][k]); } });
    n++;
  }
  return n;
};

// the twisted band: one solution, the edge once and the middle twice; with even and odd the edge is a rim
const top = [1, 1, 1, 1, 1], good = [...top, ...top.map((x) => -x)], R = X.bandRim(good);
for (const k in R) {
  const [t, , y] = k.split(" ");
  assert.equal(Math.abs(R[k]), t === "v" ? 0 : y === "1" ? 2 : 1, k);
}
assert.equal(new Set(["h 0 1", "h 1 1", "h 2 1", "h 3 1", "h 4 1"].map((k) => R[k])).size, 1);
for (const [k, v] of Object.entries(X.bandRim(Array(10).fill(1)))) assert.equal(Math.abs(v) % 2, k[0] === "h" && !k.endsWith("1") ? 1 : 0);
{
  const keys = Object.keys(R), M = Array.from({ length: 10 }, (_, i) => { const r = X.bandRim(Array.from({ length: 10 }, (_, j) => +(i === j))); return keys.map((k) => r[k] ?? 0); });
  assert.equal(rank(M), 10); // no skin
  const V = 5 * 3, E = keys.length;
  assert.equal(E, 5 * 3 + 5 * 2), assert.equal(E - V + 1 - 10, 1); // one hole
}

// two threads: both counts agree, and by turns or never
for (let k = 0; k < 64; k++) {
  const over = X.crossings.map((_, i) => !!((k >> i) & 1));
  close(X.linking(over) + X.crossings.reduce((s, c, i) => s + (over[i] ? 0 : c.sign), 0), 0);
}
assert.equal(X.linking(Array(6).fill(true)), 0), assert.equal(Math.abs(X.linking([1, 0, 1, 0, 1, 0])), 3);
for (const c of X.crossings) X.first(c.t).forEach((v, i) => close(v, X.second(c.t)[i]));

// the cloud: bars against the account at many distances, and the hexagon
const net = (P, t) => {
  const E = [], id = new Map(), F = [];
  P.forEach((p, i) => P.slice(0, i).forEach((q, j) => X.dist(p, q) <= t && (id.set(`${j} ${i}`, E.length), E.push([j, i]))));
  for (const [a, b] of E) for (let c = b + 1; c < P.length; c++) if (id.has(`${a} ${c}`) && id.has(`${b} ${c}`)) F.push([id.get(`${a} ${b}`), id.get(`${a} ${c}`), id.get(`${b} ${c}`)]);
  return [P.length, E, F];
};
for (const k in X.clouds) {
  const { bars } = X.bars(X.clouds[k]);
  for (let t = 0.013; t < 2.4; t += 0.057) assert.equal(bars.filter(([a, b]) => a <= t && t < b).length, X.account(...net(X.clouds[k], t)).h, `${k} at ${t}`);
}
const hexagon = X.bars(X.clouds.hexagon).bars;
assert.equal(hexagon.length, 1), close(hexagon[0][0], 1), close(hexagon[0][1], X.HEAR);
{
  const [V, E, F] = net(X.clouds.hexagon, X.HEAR + 1e-6), G = net(X.clouds.hexagon, 2.0001);
  assert.deepEqual([V, E.length, F.length], [6, 12, 8]), assert.deepEqual(X.account(V, E, F), { p: 1, h: 0, c: 1 });
  assert.deepEqual([G[1].length, G[2].length], [15, 20]), assert.deepEqual(X.account(...G), { p: 1, h: 0, c: 10 });
}

// the shuffles
const swap = (i) => (s) => { const t = [...s]; [t[i], t[i + 1]] = [t[i + 1], t[i]]; return t; };
let cups = [1, 2, 3];
const steps = [0, 1, 0, 1].map((i) => (cups = swap(i)(cups)).join(""));
assert.deepEqual(steps, ["213", "231", "321", "312"]);

// the drilled cube: twenty small cubes of twenty-seven, its surface and its scaffolding
{
  const wood = new Set();
  for (let x = 0; x < 3; x++) for (let y = 0; y < 3; y++) for (let z = 0; z < 3; z++) if ([x, y, z].filter((v) => v === 1).length < 2) wood.add([x, y, z].join());
  assert.equal(wood.size, 20);
  const V = new Set(), E = new Set(), F = new Set();
  for (const c of wood) {
    const p = c.split(",").map(Number);
    for (let a = 0; a < 3; a++) for (const s of [0, 1]) {
      const q = [...p];
      q[a] += s ? 1 : -1;
      if (wood.has(q.join())) continue;
      const m = p.map((v) => 2 * v + 1);
      m[a] += s ? 1 : -1;
      F.add(m.join());
      const [b, d] = [0, 1, 2].filter((i) => i !== a);
      for (const [i, j] of [[b, d], [d, b]]) for (const u of [-1, 1]) {
        const e = [...m];
        e[i] += u, E.add(e.join());
        for (const w of [-1, 1]) { const v = [...e]; v[j] += w, V.add(v.join()); }
      }
    }
  }
  assert.equal(V.size - E.size + F.size, -8);
}

// the shape made of numbers
const primesOf = (n) => { const l = []; for (let p = 2; n > 1; p++) while (n % p === 0) l.push(p), (n /= p); return l; };
const mu = (n) => { const l = primesOf(n); return new Set(l).size < l.length ? 0 : (-1) ** l.length; };
for (const n of [30, 100, 500]) {
  let left = 0, M = 0;
  for (let k = 1; k <= n; k++) { M += mu(k); if (k > 1 && mu(k)) left += (-1) ** (primesOf(k).length - 1); }
  assert.equal(left, 1 - M);
  if (n === 30) assert.equal(left, 4);
}
{
  const P = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29], E = [];
  P.forEach((p, i) => P.slice(0, i).forEach((q, j) => p * q <= 30 && E.push([j, i])));
  const f = [[0, 1], [0, 2], [1, 2]].map((e) => E.findIndex((x) => x.join() === e.join()));
  assert.equal(E.length, 7), assert.deepEqual(X.account(10, E, [f]), { p: 5, h: 1, c: 0 });
}

// exchange rates: the triangles with one currency give all rounds
for (const n of [3, 4, 5, 7]) {
  const E = [], id = new Map();
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) id.set(`${a} ${b}`, E.length), E.push([a, b]);
  const T = [];
  for (let a = 1; a < n; a++) for (let b = a + 1; b < n; b++) T.push([id.get(`0 ${a}`), id.get(`0 ${b}`), id.get(`${a} ${b}`)]);
  assert.equal(T.length, ((n - 1) * (n - 2)) / 2), assert.deepEqual(X.account(n, E, T), { p: 1, h: 0, c: 0 });
}
console.log("homology: all numbers agree");
