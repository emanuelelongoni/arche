// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not ${b}`), range = X.range;
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// judges: the formulas against the drawn line; a thousand teeth; one judge content and another one furious, in both ways
for (const [n, h, p] of [[3, 0.2, 0.9], [17, 0.6, 0.3], [1, 1, 0.01]]) {
  const T = X.teeth(n, h, p), r = X.toothed(n, h, p);
  close(X.lengthOf(T), r.length);
  close(T.slice(1).reduce((s, q, i) => s + ((q[0] - T[i][0]) * (q[1] + T[i][1])) / 2, 0), r.area);
}
close(X.toothed(1000, 0.01, 1).length, 20, 0.05);
assert.deepEqual(X.moods(X.toothed(3, 0.2, 0.9)), [1, 1, 1]);
assert.deepEqual(X.moods(X.toothed(40, 0.05, 1)), [0, 0, 2]);
assert.deepEqual(X.moods(X.toothed(1, 1, 0.02)), [2, 0, 2]);

// the leash: the dog that turns back needs 1/2; ways for stones; the piece
const straight = { person: [[0, 0], [3, 0]], dog: [[0, 0], [2, 0], [1, 0], [3, 0]] };
close(X.shortest(straight), 0.5, 0.03);
const ways = (m, n) => {
  const T = range(m).map(() => Array(n).fill(1n));
  for (let i = 1; i < m; i++) for (let j = 1; j < n; j++) T[i][j] = T[i - 1][j] + T[i][j - 1] + T[i - 1][j - 1];
  return T[m - 1][n - 1];
};
assert.equal(ways(3, 3), 13n), assert.equal(ways(20, 20), 45849429914943n);
// the table against all ways
for (let k = 0; k < 60; k++) {
  const d = range(4).map(() => range(4).map(rnd)), all = (i, j) => (i === 3 && j === 3 ? d[3][3] : Math.max(d[i][j], Math.min(...[[1, 0], [0, 1], [1, 1]].filter(([a, b]) => i + a < 4 && j + b < 4).map(([a, b]) => all(i + a, j + b)))));
  close(X.hops(d), all(0, 0));
}
const best = X.shortest();
console.log("shortest leash in the piece", best.toFixed(3));
assert(best > 1.25 && best < 2.3);
// with a leash a little longer somebody who pulls well arrives: search over the grid with the piece's own step
const reach = (leash) => {
  const N = 125, ok = range(N + 1).map(() => Array(N + 1).fill(false));
  for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) ok[i][j] = X.apart(i / N, j / N) <= leash && (i + j === 0 || (i && ok[i - 1][j]) || (j && ok[i][j - 1]) || (i && j && ok[i - 1][j - 1]));
  return ok[N][N];
};
assert(reach(best + 0.05) && !reach(best - 0.05));
assert(X.apart(0, 0) < 0.82 && X.apart(1, 1) < 0.82);

// the reports: the rule of the proof always works, the other question does not
for (let k = 0; k < 20000; k++) {
  const w = range(16).map(() => (k % 2 ? 2 * rnd() - 1 : rnd() < 0.5 ? 1 : -1));
  assert(X.errorOf(w, X.byRule(w)) <= 0.125 + 1e-9);
}
X.walks.forEach((w) => {
  assert(X.errorOf(w, X.byRule(w)) <= 0.125 + 1e-9);
  assert(X.errorOf(w, X.byRule(w, false)) > 0.13, "the question about now should fail");
  const good = range(128).filter((m) => X.errorOf(w, range(7).map((i) => !!((m >> i) & 1))) <= 0.125 + 1e-9).length;
  console.log("reports that serve", good);
  assert(good >= 1 && good <= 12);
});
// 2^(n-1) walks at full speed are pairwise more than 2/n apart
for (let n = 2; n <= 8; n++) {
  const all = range(2 ** (n - 1)).map((m) => range(n - 1).reduce((l, i) => [...l, l.at(-1) + ((m >> i) & 1 ? 1 : -1) / (n - 1)], [0]));
  all.forEach((a, i) => all.slice(i + 1).forEach((b) => assert(Math.max(...a.map((v, j) => Math.abs(v - b[j]))) > 2 / n)));
}

// tacking: the fewest turns against all courses that turn at small steps
for (const c of Object.values(X.channels)) {
  let now = new Map([["0,1", 0], ["0,-1", 0]]);
  for (let k = 1; k <= 200; k++) {
    const next = new Map();
    for (const [key, t] of now) for (const e of [1, -1]) {
      const [x, d] = key.split(",").map(Number), y = x + e, turns = t + (e !== d ? 1 : 0);
      if (Math.abs(y / 200 - c.mid(k / 200)) > c.half + 1e-9) continue;
      const id = `${y},${e}`;
      if (!(next.get(id) <= turns)) next.set(id, turns);
    }
    now = next;
  }
  assert.equal(Math.min(...now.values()), X.fewest(c), c.name);
  console.log(c.name, X.fewest(c));
}

// the forest: two sides of the triangle; widths
const s = 2 / Math.sqrt(3), two = [[0, 0], [s / 2, 1], [s, 0]];
close(X.narrowest(two).width, 1, 1e-6), close(X.lengthOf(two), 4 / Math.sqrt(3)), close(4 / Math.sqrt(3), 2.309, 1e-3);
close(X.needed([[0.08, -0.02], [0.26, 0.44], [0.49, 0.81], [0.79, 0.4], [0.97, 0]]), 2.282, 0.01);
close(Math.sqrt(27 / 28), 0.982, 1e-3);
assert(X.needed([[0.5, 0.75], [1.05, 1.15], [1.6, 0.8], [2.1, 1.2], [2.65, 0.85]]) > 3);

// late: one round; the gap gets small; the track 2√|x|
close(X.greatestGap([X.skate(X.rinks.round, 0).at(-1)], [[1, 0]]), 0, 1e-3);
for (const r of Object.values(X.rinks)) {
  const T = X.skate(r, 0), g = [0.2, 0.1, 0.05, 0.01].map((d) => X.greatestGap(T, X.skate(r, d)));
  console.log(r.name, g.map((v) => v.toFixed(2)).join(" "));
  assert(g[0] > g[1] && g[1] > g[2] && g[2] > g[3] && g[3] < 0.4);
}
for (const t of [0.1, 0.7]) close(2 * t, 2 * Math.sqrt(t * t));

// clocks
close(21600 / 365.25, 59, 0.2), close(X.clockGap(1, 21600), 2), close(X.clockGap(1e-6, 21600e6), 2);
for (let k = 0; k < 300; k++) {
  const r = 10 ** (-6 + 8 * rnd()), T = 10 ** (5 * rnd());
  let most = 0;
  for (let i = 0; i <= 4000; i++) most = Math.max(most, 2 * Math.abs(Math.sin(X.lagAngle(r, (T * i) / 4000) / 2)));
  close(X.clockGap(r, T), most, 2e-2 + (X.lagAngle(r, T) > 3000 ? 0.5 : 0));
}

// hills and hollows: nowhere steeper than 1 for the greatest difference of the coordinates
const bump = (p, sign) => {
  const cell = p.map((v) => Math.min(8, Math.floor(9 * v))), d = Math.min(...p.map((v, i) => Math.min(v - cell[i] / 9, (cell[i] + 1) / 9 - v)));
  return d * (sign(cell) ? 1 : -1);
};
const signs = range(81).map(() => rnd() < 0.5), sign = ([a, b]) => signs[9 * a + b];
for (let k = 0; k < 40000; k++) {
  const p = [rnd(), rnd()], q = k % 2 ? [rnd(), rnd()] : p.map((v) => Math.min(1, Math.max(0, v + 0.1 * (rnd() - 0.5))));
  assert(Math.abs(bump(p, sign) - bump(q, sign)) <= Math.max(...p.map((v, i) => Math.abs(v - q[i]))) + 1e-12);
}
assert.equal(9 ** 10, 3486784401), assert(1 / 9 > 2 / 20);

// the best imitation
for (let k = 0; k < 200; k++) {
  const N = 40, h = range(N + 1).map(() => rnd()), x = (i) => i / N, e = Math.max(...h.flatMap((a, i) => h.map((b, j) => (Math.abs(a - b) - Math.abs(x(i) - x(j))) / 2)));
  const g = h.map((_, i) => Math.min(...h.map((b, j) => b + Math.abs(x(i) - x(j)))) + e);
  close(Math.max(...g.map((v, i) => Math.abs(v - h[i]))), e, 1e-12);
  g.forEach((v, i) => i && assert(Math.abs(v - g[i - 1]) <= 1 / N + 1e-12));
}
console.log("all numbers hold");
