// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const subsets = (n, k, from = 0) => (k ? range(n).slice(from).flatMap((i) => subsets(n, k - 1, i + 1).map((s) => [i, ...s])) : [[]]);
const degrees = (s) => s.corners.map((_, i) => s.edges.filter((e) => e.ends.includes(i)).length);

// cutting: Euler's equation, 2n - 4, two corners more for a cut at one corner, never more than two
{
  let most = 0;
  for (let k = 0; k < 60; k++) {
    let s = X.cube();
    for (let i = 0; i < 8; i++) {
      const c = int(s.corners.length), d = X.knife(s, c, 0.02 + 0.8 * rnd()), off = X.goes(s, d).length, t = X.cut(s, d);
      const V = t.corners.length, n = t.walls.length;
      assert.equal(V - t.edges.length + n, 2);
      assert(V <= 2 * n - 4);
      if (degrees(t).every((x) => x === 3)) assert.equal(V, 2 * n - 4);
      if (off === 1 && degrees(s)[c] === 3) assert.equal(V, s.corners.length + 2);
      most = Math.max(most, V - s.corners.length);
      assert(!/NaN|undefined/.test(X.cutWords(s, t)));
      s = t;
    }
  }
  assert.equal(most, 2);
}
assert.equal((100 * 99 * 98) / 6, 161700);

// sinking: the same totals however the simple solid hangs, and 1, n - 3, n - 3, 1
for (const name of ["cut", "prism", "odd"]) {
  const s = X.solids[name](), n = s.walls.length;
  assert(degrees(s).every((x) => x === 3), name);
  for (let k = 0; k < 200; k++) {
    const h = X.turned(s.corners, 7 * rnd(), 7 * rnd()).map((x) => x[2]);
    if (X.apart(h)) assert.deepEqual(X.tally(X.arrivals(h, s.edges), 3), [1, n - 3, n - 3, 1]);
  }
}
// the pyramid: 1, 2, 1, 0, 1 with the tip up and 1, 1, 2, 1, 0 with the tip down
{
  const s = X.solids.pyramid(), at = (b) => X.tally(X.arrivals(X.turned(s.corners, 0.4, b).map((x) => x[2]), s.edges), 4);
  assert.equal(s.corners.length, 5);
  assert.deepEqual(at(0.12), [1, 2, 1, 0, 1]);
  assert.deepEqual(at(Math.PI - 0.12), [1, 1, 2, 1, 0]);
}

// two yards
for (let a = 3; a < 8; a++) for (let b = 3; b < 8; b++) {
  const { pairs } = X.yards(a, b), h = X.tally(pairs.map((p) => p.n), 4), n = a + b;
  assert.deepEqual(h, [1, n - 4, a * b - 2 - 2 * (n - 4), n - 4, 1]);
  assert.equal(a * b, (n * (n - 3)) / 2 - (a * (a - 3)) / 2 - (b * (b - 3)) / 2);
  assert(X.apart(pairs.map((p) => p.h)), `${a} ${b}`);
}
assert.deepEqual(X.tally(X.yards(3, 3).pairs.map((p) => p.n), 4), [1, 2, 3, 2, 1]);

// the solid of curves: the corners by trying all choices, against the formulas and the dominoes
for (let d = 2; d < 8; d++) for (let n = d + 1; n < 13; n++) {
  const good = subsets(n, d).filter((c) => X.side(c.map((i) => i + 1), n));
  assert.equal(good.length, X.most(n, d), `${n} ${d}`);
  if (d === 4) {
    assert.equal(good.length, (n * (n - 3)) / 2);
    for (const c of subsets(n, 4)) {
      const has = new Set(c), ring = range(n), start = ring.find((i) => !has.has(i));
      let run = 0, even = true;
      for (let i = 0; i <= n; i++) has.has((start + i) % n) ? run++ : ((even &&= run % 2 === 0), (run = 0));
      assert.equal(even, !!X.side(c.map((i) => i + 1), n));
    }
  }
  // the bounds for h add up to the same
  const h = range(d + 1).map((i) => X.choose(n - d - 1 + Math.min(i, d - i), Math.min(i, d - i)));
  assert.equal(h.reduce((s, x) => s + x), X.most(n, d));
}
assert.deepEqual(range(8).map((i) => X.most(10, i + 2)), [10, 16, 35, 42, 50, 40, 25, 10]);
assert.equal(X.most(20, 10), 4004), assert.equal(X.most(100, 4), 4850), assert.equal(X.most(100, 3), 196), assert.equal(X.choose(20, 10), 184756);

// bakeries: never more than 3n - 6 borders, four can all be neighbours, five cannot
for (let k = 0; k < 400; k++) {
  const n = 3 + int(8), shops = range(n).map(() => [600 * rnd(), 400 * rnd()]), b = X.borders(shops);
  assert(b.length <= 3 * n - 6);
  assert(!/NaN|undefined/.test(X.borderWords(b, n, 1)));
  for (const e of b) {
    const t = e.lo === -Infinity ? (e.hi === Infinity ? 0 : e.hi - 1) : e.hi === Infinity ? e.lo + 1 : (e.lo + e.hi) / 2, x = [e.m[0] + t * e.d[0], e.m[1] + t * e.d[1]], far = shops.map((p) => Math.hypot(p[0] - x[0], p[1] - x[1])), r = Math.min(...far);
    close(far[e.i], r, 1e-5), close(far[e.j], r, 1e-5);
  }
}
assert.equal(X.borders([[0, 0], [10, 0], [5, 9], [5, 3]]).length, 6);

// the curve in space: a ball through any two points with all others outside
for (let k = 0; k < 500; k++) {
  const s = 6 * rnd() - 3, u = 6 * rnd() - 3, { c, r, R } = X.ball(s, u), d = (t) => Math.hypot(...X.point(t).map((x, i) => x - c[i]));
  close(R[6], 1), close(R[5], 0), close(R[4], 1);
  close(d(s), r, 1e-6), close(d(u), r, 1e-6);
  for (let t = -4; t <= 4; t += 0.05) if (Math.abs(t - s) > 0.1 && Math.abs(t - u) > 0.1) assert(d(t) > r);
}

{
  // the six points of the piece
  const pts = [-0.9, -0.54, -0.18, 0.18, 0.54, 0.9].map(X.point);
  for (const [i, j] of subsets(6, 2)) {
    const { c, r } = X.smallBall(pts, i, j), far = pts.map((p) => Math.hypot(...p.map((x, m) => x - c[m])));
    far.forEach((d, k) => (k === i || k === j ? close(d, r, 1e-6) : assert(d > r + 0.002, `${i} ${j} ${k}`)));
  }
}

// the squeezed cube: a way up through all corners, along edges; one edge leads from the bottom to the top
for (let d = 1; d < 11; d++) {
  const way = X.longWay(d), h = way.map((b) => X.squeezed(b).at(-1));
  assert.equal(new Set(way.map(String)).size, 2 ** d);
  way.forEach((b, i) => i && (assert(h[i] > h[i - 1]), assert.equal(b.filter((x, k) => x !== way[i - 1][k]).length, 1)));
  assert.equal(h.at(-1), 1);
}
assert(2 ** 50 > 1e15);

// arrows on the net of the cube: the smallest sum is 27, and only faces can come first in good arrows
{
  const faces = new Set();
  let least = Infinity, good = 0;
  for (let m = 0; m < 4096; m++) {
    const up = X.net.map((_, i) => !!(m & (1 << i)));
    if (X.round(up)) continue;
    const s = X.total(up);
    least = Math.min(least, s);
    if (s !== 27) continue;
    good++;
    for (const H of [4, 6, 7].flatMap((k) => subsets(8, k))) {
      const inside = (v) => H.includes(v), deg = H.map((v) => X.net.filter(([a, b]) => (a === v && inside(b)) || (b === v && inside(a))).length);
      if (new Set(deg).size === 1 && deg[0] >= 2 && !X.net.some(([a, b], i) => { const [f, t] = up[i] ? [a, b] : [b, a]; return !inside(f) && inside(t); })) faces.add(H.join(""));
    }
  }
  assert.equal(least, 27);
  assert.equal(faces.size, 6);
  assert(good > 0 && [...faces].every((f) => f.length === 4));
  assert(!X.round(X.firstArrows) && X.total(X.firstArrows) > 27);
}
// how many arrows must be turned round at least to come from the first arrows to 27
{
  let least = 99;
  for (let m = 0; m < 4096; m++) {
    const up = X.net.map((_, i) => !!(m & (1 << i)));
    if (!X.round(up) && X.total(up) === 27) least = Math.min(least, up.filter((x, i) => x !== X.firstArrows[i]).length);
  }
  assert.equal(least, 4);
}

// two triangles in four dimensions: every two corners are an edge
{
  const tri = (t) => range(3).map((i) => [Math.cos(t + 2.1 * i), Math.sin(t + 2.1 * i)]), P = [...tri(0.2).map((p) => [...p, 0, 0]), ...tri(1).map((p) => [0, 0, ...p])];
  const through = (p, q) => { const D = p[0] * q[1] - p[1] * q[0]; return [(q[1] - p[1]) / D, (p[0] - q[0]) / D]; };
  const f = (list, i, j) => through(list[i], list[j]), A = tri(0.2), B = tri(1), mean = (L, i) => { const [j, k] = [0, 1, 2].filter((x) => x !== i), a = f(L, i, j), b = f(L, i, k); return a.map((x, t) => (x + b[t]) / 2); };
  for (const [i, j] of subsets(6, 2)) {
    const g = j < 3 ? [...f(A, i, j), 0, 0] : i > 2 ? [0, 0, ...f(B, i - 3, j - 3)] : [...mean(A, i), ...mean(B, j - 3)];
    P.forEach((p, k) => (k === i || k === j ? close(X.dot(g, p), 1) : assert(X.dot(g, p) < 1 - 1e-9)));
  }
}

// regions, seven edges
for (let n = 1; n < 9; n++) {
  // count the regions of n lines by adding one line after the other: a new line is cut into (crossings + 1) pieces
  assert.equal(range(n).reduce((s, k) => s + k + 1, 1), X.choose(n, 2) + n + 1);
  assert.equal(range(n).reduce((s, k) => s + X.choose(k, 2) + k + 1, 1), X.choose(n, 3) + X.choose(n, 2) + n + 1);
}
for (let E = 1; E < 60; E++) {
  let possible = false;
  for (let V = 4; V < E; V++) { const n = E + 2 - V; if (n > 3 && 3 * V <= 2 * E && 3 * n <= 2 * E) possible = true; }
  assert.equal(possible, E >= 6 && E !== 7, `${E}`);
}

// all orders: how many k stand to the left of k + 1, and the demands
for (let n = 2; n < 8; n++) {
  const orders = (list) => (list.length ? list.flatMap((x, i) => orders(list.filter((_, j) => j !== i)).map((r) => [x, ...r])) : [[]]), all = orders(range(n).map((i) => i + 1));
  const h = Array(n).fill(0), g = (k) => (k * (k + 1)) / 2;
  for (const o of all) {
    h[range(n - 1).filter((k) => o.indexOf(k + 1) < o.indexOf(k + 2)).length]++;
    if (n < 6) assert.equal(range(2 ** n).filter((m) => { const A = range(n).filter((i) => m & (1 << i)), x = A.reduce((s, i) => s + o[i], 0); assert(x >= g(A.length)); return A.length && A.length < n && x === g(A.length); }).length, n - 1);
  }
  assert.equal(h[1], 2 ** n - n - 1);
  assert.deepEqual(h, [...h].reverse());
  if (n === 4) assert.deepEqual(h, [1, 11, 11, 1]);
}
// deep cuts, again and again at the same place: the piece stops before the numbers become wrong
{
  let s = X.cube(), k = 0;
  for (let next; k < 60 && X.sound((next = X.cut(s, X.knife(s, 0, 0.8)))); k++) (s = next), assert.equal(s.corners.length, 2 * s.walls.length - 4);
  assert(k > 2 && k < 60);
}
console.log("polytopes: all numbers agree");
