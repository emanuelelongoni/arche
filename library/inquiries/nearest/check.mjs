// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, dot, minus, plus, squares, nearest } = X;
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
let seed = 41;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n), some = (n) => range(n).map(() => int(9) - 4);

// the hill
{
  const h = { A: 31, B: 54, C: 40 };
  assert.deepEqual(X.mistakes(h), [2, 2, -3, -1, -1]);
  assert.equal(squares(X.mistakes(h)), 19);
  for (const a of range(21)) for (const b of range(21)) for (const c of range(21)) if (a !== 10 || b !== 10 || c !== 10) assert(squares(X.mistakes({ A: 21 + a, B: 44 + b, C: 30 + c })) > 19);
}
// shadows and nearest points
{
  assert(nearest([3, 0, 3], [[1, 1, 0], [0, 1, 1]]).every((a, i) => Math.abs(a - [1, 2, 1][i]) < 1e-12));
  for (let t = 0; t < 200; t++) {
    const x = some(5), us = [some(5), some(5), some(5)], p = nearest(x, us);
    for (const u of us) close(dot(minus(x, p), u), 0, 1e-9);
    const q = us.reduce((s, u) => plus(s, u, int(5) - 2), p.map(() => 0));
    close(squares(minus(x, q)), squares(minus(x, p)) + squares(minus(p, q)), 1e-9);
  }
}
// currents
{
  const heat = (p, q) => squares(X.currents(p, q).map((w) => w[2])), h = { A: 0, B: 3, C: 4, S: 5 };
  assert.equal(heat(3, 1), 40);
  for (const p of range(81)) for (const q of range(81)) assert(heat(p / 10, q / 10 - 2) >= 40 - 1e-9);
  for (const [a, b, i] of X.currents(3, 1)) assert.equal(h[a] - h[b], i);
}
// rays: every step brings the picture nearer, and in the end to the solution nearest to the empty picture
{
  const units = (ds) => ds.flatMap((d) => X.rays(d).map((r) => range(64).map((i) => +r.includes(i))));
  for (const k of [2, 4, 8]) {
    const ds = X.directions.slice(0, k), z = nearest(X.hidden, units(ds));
    let x = range(64).map(() => 0), far = Infinity;
    for (let t = 0; t < 400 * k; t++) {
      const y = X.correct(x, ds[t % k]);
      close(squares(minus(X.hidden, y)), squares(minus(X.hidden, x)) - squares(minus(y, x)), 1e-9);
      const d = squares(minus(z, y));
      assert(d <= far + 1e-12);
      (x = y), (far = d);
    }
    assert(Math.sqrt(far) < (k === 8 ? 0.2 : 1e-3), `${k}: ${far}`);
    if (k === 2) assert(squares(minus(z, X.hidden)) > 1);
    if (k === 8) assert(squares(minus(z, X.hidden)) < 1e-9);
  }
  // a ghost for rows, columns and both slanting directions
  const g = new Map();
  for (const [a, b, s] of [[1, 0, 1], [1, 2, 1], [0, 1, -1], [2, 1, -1]]) for (const [c, d, r] of [[0, 0, 1], [3, 3, 1], [3, 0, -1], [0, 3, -1]]) g.set(`${a * 7 + c},${b * 7 + d}`, (g.get(`${a * 7 + c},${b * 7 + d}`) ?? 0) + s * r);
  const n = 20, x = range(n * n).map((i) => g.get(`${i % n},${Math.floor(i / n)}`) ?? 0);
  assert(squares(x) > 0);
  for (const d of X.directions.slice(0, 4)) for (const r of X.rays(d, n)) assert.equal(X.sum(x, r), 0);
  close(Math.log(2) / -Math.log(Math.cos(Math.PI / 180)), 4550, 1e-3);
}
// sums that contradict each other, with whole steps and with small ones
for (const l of [1, 0.5, 0.01]) { let x = 5; for (let t = 0; t < 5000; t++) (x -= l * x), (x += l * (2 - x)); close(x, 2 / (2 - l)); }
// the nearest function with bends at given places, in the product of the slopes, agrees with f there
{
  const f = (x) => x ** 3 - 2 * x * x + x, N = 6000, cut = [0, 0.2, 0.5, 0.7, 1], hat = (i) => (x) => Math.max(0, x < cut[i] ? (x - cut[i - 1]) / (cut[i] - cut[i - 1]) : (cut[i + 1] - x) / (cut[i + 1] - cut[i]));
  const slopes = (g) => range(N).map((k) => (g((k + 1) / N) - g(k / N)) * Math.sqrt(N)), p = nearest(slopes(f), [1, 2, 3].map((i) => slopes(hat(i))));
  let y = 0;
  p.forEach((v, k) => { y += v / Math.sqrt(N); if (cut.some((c) => Math.abs(c - (k + 1) / N) < 1e-9)) close(y, f((k + 1) / N), 1e-6); });
}
// powers
{
  for (let t = 0; t < 100; t++) {
    const ns = range(10).filter(() => rnd() < 0.4), rest = range(12).filter((k) => !ns.includes(k)), m = rest[int(rest.length)], c = X.numbers(m, ns), P = [[m, 1], ...ns.map((n, i) => [n, -c[i]])], with_ = (s) => P.reduce((v, [n, a]) => v + a / (n + s + 1), 0);
    for (const n of ns) assert(Math.abs(with_(n)) < 1e-6);
    close(with_(m), X.distance(m, ns) ** 2, 1e-3);
  }
  close(X.distance(10, range(10)), 1 / (Math.sqrt(21) * 184756));
  close(X.distance(1, [0]), Math.sqrt(1 / 12));
}
// averages in three senses
{
  const x = [10.1, 10.2, 10.2, 10.4, 19.6], at = (f) => range(1001).map((i) => 10 + i / 100).sort((a, b) => f(a) - f(b))[0];
  close(at((c) => x.reduce((s, a) => s + (a - c) ** 2, 0)), 12.1);
  close(at((c) => x.reduce((s, a) => s + Math.abs(a - c), 0)), 10.2);
  close(at((c) => Math.max(...x.map((a) => Math.abs(a - c)))), 14.85);
}
// the equation with the middle: from a product it holds, and the two other sizes break it
{
  const sizes = { one: (p) => Math.abs(p[0]) + Math.abs(p[1]), most: (p) => Math.max(...p.map(Math.abs)) }, sum = (f) => f([1, 1]) ** 2 + f([1, -1]) ** 2;
  assert.deepEqual([sum(sizes.one), sum(sizes.most), 2 * sizes.one([1, 0]) ** 2 + 2 * sizes.most([0, 1]) ** 2], [8, 2, 4]);
}
// shapes that touch a line
for (let t = 0; t < 200; t++) {
  const a = [Math.cos(t / 9), Math.sin(t / 9)], b = 1 + rnd(), len = { circle: (p) => Math.hypot(...p), corner: (p) => Math.abs(p[0]) + Math.abs(p[1]), side: (p) => Math.max(Math.abs(p[0]), Math.abs(p[1])) };
  for (const k in X.touch) {
    const r = X.touch[k].far(a, b);
    for (const p of X.touch[k].at(a, b)) close(dot(a, p), b), close(len[k](p), r);
    for (const s of range(41)) assert(len[k]([a[0] * b - a[1] * (s - 20) / 4, a[1] * b + a[0] * (s - 20) / 4]) >= r - 1e-9);
  }
}
// the grid: short arrows and long arrows make the same points, and rounding with the long ones is often wrong
{
  let bad = 0, few = 0;
  assert.equal(Math.round(X.long[0][0] * X.long[1][1] - X.long[0][1] * X.long[1][0]), X.short[0][0] * X.short[1][1] - X.short[0][1] * X.short[1][0]);
  for (let t = 0; t < 2000; t++) {
    const x = [300 * rnd() - 150, 300 * rnd() - 150], b = squares(minus(X.best(x), x)), off = (B) => squares(minus(X.rounded(x, B), x));
    assert(off(X.long) >= b - 1e-6 && off(X.short) >= b - 1e-6);
    if (off(X.long) > b + 1e-6) bad++;
    if (off(X.short) > b + 1e-6) few++;
    assert(Math.sqrt(off(X.long)) <= (Math.hypot(...X.long[0]) + Math.hypot(...X.long[1])) / 2);
  }
  assert(bad > 800 && few < 200, `${bad} ${few}`);
}
// the problems
{
  for (let t = 0; t < 50; t++) {
    const m = 4, a = range(m).map(() => some(m)), flat = (T) => T.flat(), unit = (i, j) => range(m).map((r) => range(m).map((c) => +(r === i && c === j)));
    const sym = range(m).flatMap((i) => range(i + 1).map((j) => { const u = unit(i, j); u[j][i] = 1; return flat(u); }));
    nearest(flat(a), sym).forEach((v, k) => assert(Math.abs(v - (a[Math.floor(k / m)][k % m] + a[k % m][Math.floor(k / m)]) / 2) < 1e-9));
    const away = [...range(m).map((i) => flat(range(m).map((r) => range(m).map(() => +(r === i))))), ...range(m).map((j) => flat(range(m).map(() => range(m).map((c) => +(c === j)))))];
    const row = a.map((r) => r.reduce((s, v) => s + v) / m), col = range(m).map((j) => a.reduce((s, r) => s + r[j], 0) / m), g = row.reduce((s, v) => s + v) / m;
    minus(flat(a), nearest(flat(a), away)).forEach((v, k) => assert(Math.abs(v - (flat(a)[k] - row[Math.floor(k / m)] - col[k % m] + g)) < 1e-9));
    const P = range(m).flatMap((i) => range(i).map((j) => [i, j])), d = P.map(() => int(9) - 4), h = range(m).map((i) => P.reduce((s, [p, q], k) => s + (p === i ? d[k] : q === i ? -d[k] : 0), 0) / m);
    const best = nearest(d, range(m).map((i) => P.map(([p, q]) => +(p === i) - +(q === i))));
    P.forEach(([p, q], k) => assert(Math.abs(best[k] - (h[p] - h[q])) < 1e-9));
  }
}
console.log("nearest: all right");
