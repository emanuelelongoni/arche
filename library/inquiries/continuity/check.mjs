// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

// no zigzag with few corners has every height twice, and the endless one has each three times
{
  const all = (n, top) => (n ? all(n - 1, top).flatMap((h) => Array.from({ length: top + 1 }, (_, k) => [...h, k])) : [[]]);
  for (let n = 2; n <= 6; n++) for (const h of all(n, 4)) {
    const { on, between } = X.counts(h, 4), met = [...on, ...between].filter(Boolean);
    assert(met.some((c) => c !== 2));
    if (n > 2) assert(new Set(met).size > 1 || met[0] === 1 || met[0] === Infinity);
  }
  for (const [m, n] of [[2, 3], [3, 5], [4, 7]]) {
    const h = [20];
    for (let i = 0; i < 60; i++) h.push(h.at(-1) + (i % 2 ? -(m - 1) : m));
    const { on, between } = X.counts(h, 90);
    for (let k = 32; k < 45; k++) assert(on[k] === n && between[k] === n);
  }
}
// the table: a quarter of a turn, and the rectangle
for (let d = 0; d < 360; d += 7) near(X.gap(d + 90, 90), -X.gap(d, 90));
for (const alpha of [90, 55]) {
  const g = Array.from({ length: 181 }, (_, d) => X.gap(d, alpha));
  assert(Math.max(...g) > 0.5 && Math.min(...g) < -0.5);
}
// beads
{
  const r = X.random(5), list = [...X.necklaces, ...Array.from({ length: 500 }, () => X.mixed(r))];
  for (const b of list) {
    const dark = [...b].filter((x) => x === "1").length;
    assert(b.length === 16 && dark % 2 === 0 && dark > 0 && dark < 16);
    assert(Array.from({ length: 9 }, (_, i) => X.inWindow(b, i)).includes(dark / 2));
  }
}
// climbers
{
  const w = X.walk(X.ways), [f, g] = X.ways;
  assert.deepEqual(w[0], [0, 0]);
  w.at(-1).forEach((v) => near(v, 1));
  for (let i = 0; i <= 1000; i++) {
    const [s, t] = X.along(w, i / 1000).point;
    near(X.height(f, s), X.height(g, t));
  }
  const net = X.net(X.ways).map((p) => p.map((q) => q.map((v) => v.toFixed(6)).join()));
  const ends = {};
  net.flat().forEach((k) => (ends[k] = (ends[k] ?? 0) + 1));
  assert.deepEqual(Object.keys(ends).filter((k) => ends[k] % 2).sort(), ["0.000000,0.000000", "1.000000,1.000000"]);
  // both turn back
  for (const k of [0, 1]) assert(w.some((p, i) => i && p[k] < w[i - 1][k] - 1e-9));
}
// periods of the tent, and five without three
for (let n = 1; n <= 12; n++) {
  const o = X.orbit(n), [p, q] = o.at(-1);
  assert.equal(new Set(o.map((x) => x[0])).size, n);
  assert.equal(2 * p <= q ? 2 * p : 2 * q - 2 * p, o[0][0]);
  o.forEach(([a, b]) => a / b <= 0.5 === 2 * a <= b || assert.fail());
}
assert.deepEqual(X.orbit(3), [[2, 7], [4, 7], [6, 7]]);
{
  const v = [0, 3, 5, 4, 2, 1], f = (x) => { const i = Math.min(4, Math.floor(x)); return v[i] + (v[i + 1] - v[i]) * (x - i); };
  let zeros = 0, last = 0;
  for (let i = 0; i <= 400001; i++) {
    const x = 1 + (4 * i) / 400001, d = Math.sign(f(f(f(x))) - x);
    if (i && d !== last) zeros++;
    last = d;
  }
  assert.equal(zeros, 1);
  let x = 1;
  const way = [x];
  for (let i = 0; i < 5; i++) way.push((x = f(x)));
  assert.deepEqual(way, [1, 3, 4, 2, 5, 1]);
}
// the egg is convex, and the longest triangle has the right angles
{
  let old = null;
  for (let i = 0; i <= 720; i++) {
    const [x, y] = X.rimWay((i * Math.PI) / 360);
    if (old) assert(old[0] * y - old[1] * x > 0);
    old = [x, y];
    const h = 1e-6, u = (i * Math.PI) / 360, a = X.rim(u - h), b = X.rim(u + h);
    near((b[0] - a[0]) / (2 * h), x, 1e-5);
    near((b[1] - a[1]) / (2 * h), y, 1e-5);
  }
  for (const us of [[0.3, 2, 4.4], [1, 1.5, 3], [0, 3, 5]]) {
    const best = X.longest(us);
    for (let i = 0; i < 3; i++) {
      const [a, b] = X.angles(best, i);
      near(a, b, 0.02);
    }
    for (let k = 0; k < 2000; k++) assert(X.length([k * 0.7, k * 1.3, k * 2.9]) <= X.length(best) + 1e-6);
  }
}
// one tolerance
for (const k of ["square", "root"]) {
  const { f, end, worst } = X.graphs[k];
  for (const d of [0.5, 0.1, 0.01]) {
    const [a, b] = worst(d), most = f(b) - f(a);
    for (let i = 0; i <= 300; i++) for (const e of [d, d / 2, d / 5]) {
      const x = ((end - e) * i) / 300;
      assert(f(x + e) - f(x) <= most + 1e-12);
    }
  }
}
near(Math.sqrt(1 / 10000), 0.01);
for (let k = 0; k < 100; k++) near(Math.sqrt(((k + 1) / 100) ** 2) - Math.sqrt((k / 100) ** 2), 0.01);
// the curve in the square
for (let n = 1; n <= 6; n++) {
  const c = X.hilbert(n), m = 2 ** n;
  assert.equal(new Set(c.map(String)).size, 4 ** n);
  c.forEach(([x, y], i) => {
    assert(Number.isInteger(x) && Number.isInteger(y) && x >= 0 && y >= 0 && x < m && y < m);
    if (i) assert.equal(Math.abs(x - c[i - 1][0]) + Math.abs(y - c[i - 1][1]), 1);
    if (n > 1) assert.deepEqual([x >> 1, y >> 1], X.hilbert(n - 1)[i >> 2]);
  });
  assert.deepEqual([c[0], c.at(-1)], [[0, 0], [m - 1, 0]]);
}
// the houses
for (let k = 1; k < 200; k++) {
  const r = X.random(k), y = Array.from({ length: 1 + (k % 7) }, r), F = (x) => y.reduce((s, v) => s + Math.abs(x - v), 0) / y.length;
  near(F(0) + F(1), 1);
}
console.log("continuity: all numbers agree");
