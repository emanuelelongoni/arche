// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

// the simplest fraction between two others, against a search
for (let i = 0; i < 400; i++) {
  const a = [(i * 37) % 60 - 20, 1 + ((i * 13) % 17)], d = [1 + (i % 7), 5 + ((i * 11) % 90)], b = [a[0] * d[1] + d[0] * a[1], a[1] * d[1]];
  const [p, q] = X.between(a, b);
  assert(X.less(a, [p, q]) && X.less([p, q], b));
  for (let r = 1; r < q; r++) for (let s = Math.floor((a[0] / a[1]) * r) - 1; s <= Math.ceil((b[0] / b[1]) * r) + 1; s++) assert(!(X.less(a, [s, r]) && X.less([s, r], b)), `${s}/${r} is simpler than ${p}/${q}`);
}
// the four players, asked the simplest fraction again and again
const play = (say, n) => {
  let l = null, u = null, t = 0;
  while (t++ < n) {
    const m = X.between(l, u), a = say(...m);
    if (!a) return { t, m };
    if (l) assert(X.less(l, m));
    if (u) assert(X.less(m, u));
    a > 0 ? (l = m) : (u = m);
  }
  return { t: null, l, u };
};
assert.deepEqual(play(X.players.ada, 40).m, [17, 12]);
{
  const { l, u } = play(X.players.bo, 40);
  assert(l[0] ** 2 < 2 * l[1] ** 2 && u[0] ** 2 > 2 * u[1] ** 2);
}
assert.equal(play(X.players.cem, 60).t, null);
assert.equal(play(X.players.dana, 60).t, null);
// Bo and Ada say the same for a while
for (const f of [[0, 1], [1, 1], [2, 1], [3, 2], [4, 3], [7, 5], [10, 7]]) assert.equal(X.players.ada(...f), X.players.bo(...f));
// a better fraction on Bo's side
for (let q = 1; q < 40; q++) for (let p = q; p < 3 * q; p++) {
  const s = p / q, t = (2 * s + 2) / (s + 2);
  near(t - s, (2 - s * s) / (s + 2));
  near(t * t - 2, (2 * (s * s - 2)) / (s + 2) ** 2);
}

// the race: the degrees decide, and the last change of the lead is where the text says
for (const [a, b, s, from] of [["x", "thousand", 1, 3], ["slow", "many", 1, 6], ["less", "half", 1, Math.log10(2000)], ["x", "less", 1, 0], ["small", "x", -1, 1.5]]) {
  const [t, e] = X.finally_(a, b);
  assert.equal(t, s);
  near(e, from, 0.021);
}
for (const a in X.runners) for (const b in X.runners) if (a !== b) assert(X.finally_(a, b)[1] < 7);

// the fence: the steps pile up at the root of 2, never reach it, and leave it again
{
  let x = 0;
  for (let i = 0; i < 40; i++) assert(x + X.reach(x) < X.R2), (x += X.reach(x));
  near(x, X.R2, 1e-9);
  x = X.R2 + X.reach(X.R2);
  let n = 0;
  while (x < 2) (x += X.reach(x)), n++;
  assert(n < 8 && n > 1);
}
// what climbs at every fraction and falls
{
  const f = (x) => (x * x < 2 ? x : x - 5);
  assert.deepEqual([f(0), f(2)], [0, -3]);
}

// the game: the first free fraction of the list, and that each listed one is out after at most as many rounds as its place
{
  const list = X.listed(60);
  assert.deepEqual(list.slice(0, 6).map((f) => f.join("/")), ["1/2", "1/3", "2/3", "1/4", "3/4", "1/5"]);
  let seed = 5;
  for (let g = 0; g < 50; g++) {
    let a = 0, b = [1, 1];
    for (let r = 1; r <= 6; r++) {
      seed = (seed * 48271) % 2147483647;
      a = Math.round(a + ((b[0] / b[1]) * X.UNIT - a) * (0.1 + (0.8 * seed) / 2147483647));
      if ((b[0] / b[1]) * X.UNIT - a < 100) break;
      const m = X.firstFree(a, b), free = (f) => X.less([a, X.UNIT], f) && X.less(f, b), at = list.find(free);
      assert(free(m), JSON.stringify([a, b, m]));
      if (at) assert.deepEqual(m, at);
      b = m;
      for (let i = 0; i < r; i++) assert(!free(list[i]));
    }
  }
}
// two rows without crossing
{
  let pairs = [];
  const F = X.listed(200), D = X.dyadics(200);
  for (let k = 0; k < 20; k++) {
    const side = k % 2, m = (side ? D : F).find((f) => !pairs.some((p) => p[side][0] * f[1] === p[side][1] * f[0])), v = m[0] / m[1];
    const i = pairs.filter((p) => p[side][0] / p[side][1] < v).length, o = 1 - side;
    const lo = i ? pairs[i - 1][o] : [0, 1], hi = i < pairs.length ? pairs[i][o] : [1, 1];
    const n = side ? X.between(lo, hi) : X.dyadic(lo[0] / lo[1], hi[0] / hi[1]), pair = [];
    pair[side] = m;
    pair[o] = n;
    pairs.splice(i, 0, pair);
    for (let j = 1; j < pairs.length; j++) for (const t of [0, 1]) assert(pairs[j - 1][t][0] / pairs[j - 1][t][1] < pairs[j][t][0] / pairs[j][t][1]);
  }
}

// wishes with the factor 5
for (let k = 0; k < 40; k++) for (const j of X.next(k)) assert(j + 0.25 >= 5 * (k + 0.25) && j + 0.75 <= 5 * (k + 0.75));
{
  const far = (y) => Math.abs(y - Math.round(y));
  let n = 0, hit = [0, 0, 0, 0];
  for (let i = 0; i < 1e6; i++) {
    const x = (i + 0.5) / 1e6;
    let m = 1;
    for (let w = 0; w < 4 && far((m *= 5) * x) >= 0.25; w++) hit[w]++;
    n++;
  }
  hit.forEach((h, w) => near(h / n, 0.5 * 0.6 ** w, 0.002));
  // the factor 3, and the best for the factor 2
  let k = 0, x = 0.5;
  for (let i = 0; i < 20; i++) k = 3 * k + 1;
  let m = 1;
  for (let i = 0; i < 20; i++) assert(far((m *= 3) * x) >= 0.25);
  for (let i = 0; i < 1000; i++) {
    const y = i / 1000;
    if (far(y) > 1 / 3) assert(far(2 * y) < 1 / 3);
  }
}

// the programs stop when the piece says so
const sum = (n) => {
  let s = n > 1 ? 1 : 0;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) s += d + (d * d === n ? 0 : n / d);
  return s;
};
const prime = (n) => {
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return n > 1;
};
const run = [
  (s) => sum(2 * s - 1) === 2 * s - 1,
  (s) => !prime(s * s + s + 41),
  (() => { let n = 27; return () => (n = n % 2 ? 3 * n + 1 : n / 2) === 1; })(),
  (s) => { const e = 2 * s + 2; for (let p = 2; p <= e / 2; p++) if (prime(p) && prime(e - p)) return false; return true; },
  (s) => { const p = Math.round(Math.SQRT2 * s); return p * p === 2 * s * s; },
  (s) => sum(6 + s) === 6 + s,
  (s) => Number.isInteger(Math.sqrt((s + 1) ** 3 + 1)),
  (s) => { let c = 0; for (let a = 1; 2 * a ** 3 <= s; a++) { const b = Math.round(Math.cbrt(s - a ** 3)); if (b >= a && a ** 3 + b ** 3 === s) c++; } return c >= 2; },
];
run.forEach((stops, i) => {
  let s = 1;
  while (s <= 20000 && !stops(s)) s++;
  assert.equal(s > 20000 ? null : s, X.programs[i][1], `program ${i + 1}`);
});
near(X.total(1e5), 1 / 4 + 1 / 8 + 1 / 64 + 1 / 128 + 1 / 256);
// peaks and a wild function on the fractions
near(1 / (1.4142 ** 2 - 2), -24819, 3000);
