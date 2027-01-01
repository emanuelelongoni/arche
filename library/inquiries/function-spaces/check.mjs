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

// the numbers on the cards stand on the right side of the bounds
assert.deepEqual([X.judgeNumbers(X.toothed(1, 0.06, 0.02))[2], X.judgeNumbers(X.toothed(1, 0.57, 0.15))[2]].map(Number).map((v) => v > 1.1 && v < 2), [true, true]);
assert(+X.judgeNumbers(X.toothed(1, 0.11, 0.91))[1] > 0.05);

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
console.log("leash for hopping on the grid with 160 parts", best.toFixed(3));
assert(best > 1.25 && best < 2.3);
// with a leash a little longer one arrives on the grid with 125 parts, by steps whose ends alone are tested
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
// the width does not depend on how the walk is turned, and agrees with a fine search over directions
for (let k = 0; k < 400; k++) {
  const P = k % 2 ? [two[0], [s / 4, 0.5], two[1], [(3 * s) / 4, 0.5], two[2]] : range(5).map(() => [3 * rnd(), 2 * rnd()]), a = 7 * rnd(), Q = P.map(([x, y]) => [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)]);
  close(X.needed(P), X.needed(Q), 1e-6 * X.needed(P));
  if (k % 2) assert(X.forestWords(Q).endsWith("Can you make it shorter?"));
  const w = X.narrowest(P).width, wide = range(3000).map((i) => P.map((p) => p[0] * Math.cos((i * Math.PI) / 3000) + p[1] * Math.sin((i * Math.PI) / 3000))).map((v) => Math.max(...v) - Math.min(...v));
  assert(w <= Math.min(...wide) + 1e-12 && Math.min(...wide) <= w + 0.01);
}
// a good walk with five points, by a search that only goes down; it does not prove that there is no better one
let P5 = [[0.0691, -0.0137], [0.1826, 0.4217], [0.4803, 0.9569], [0.8665, 0.4814], [1.0537, 0.0724]], v5 = X.needed(P5);
for (let k = 0, h = 0.01; k < 60000; k++, h = Math.max(1e-6, h * 0.9998)) {
  const Q = P5.map((p) => p.map((c) => c + h * (rnd() - 0.5))), n = X.needed(Q);
  if (n < v5) [P5, v5] = [Q, n];
}
console.log("best walk with five points that this search has found", v5.toFixed(4));
assert(v5 > 2.27829 && v5 < 2.2825 && X.forestWords(P5).includes("very close"));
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

// the words never contradict their numbers
for (let a = 0; a <= 5.56; a += 0.02) for (let b = -6; b <= 2; b += 0.05) for (const allowed of [0.01, 0.1, 0.25, 1]) {
  const said = X.clockWords(10 ** b, 10 ** a, allowed), g = said.match(/tips is ([\d.]+),/);
  assert(!/(^|[^.\d])1 (days|years|seconds)/.test(said), said);
  if (g && said.includes("You allow only")) assert(+g[1] > allowed, said);
}
assert(!X.leashWords([0.997, 1], 1.7).includes("too much"));
assert(X.leashWords([1, 1], 1.7).includes("arrived") && !X.leashWords([0.9995, 0.9995], 1.7).includes("arrived"));
assert(!X.leashWords([1 - 5e-10, 1], 1.7).includes("arrived"));
{
  // whoever pulls to the corner arrives at it exactly
  const steps = [];
  let at = [0.9, 0.9];
  for (let k = 0; k < 40; k++) at = X.pull(at, [1.2, 1.2], 2.6, steps);
  assert.deepEqual(at, [1, 1]);
}
// a step past a corner of a line is tested at the corner too
assert(X.apart(0.782, 0.878) < 1.7 && X.apart(0.786, 0.878) < 1.7 && !X.allows([0.782, 0.878], [0.786, 0.878], 1.7));
for (let k = 0; k < 4000; k++) {
  const from = [0.99 * rnd(), 0.99 * rnd()], to = from.map((v) => v + 0.004 * rnd()), most = Math.max(...range(41).slice(1).map((i) => X.apart(...from.map((v, j) => v + ((to[j] - v) * i) / 40))));
  const start = X.apart(...from);
  assert(X.allows(from, to, Math.max(start, most) + 0.01) && (most <= start || !X.allows(from, to, most - 1e-9)));
}
// the bounds of the third judge, met exactly
assert.equal(X.moods(X.toothed(1, 0.1, 0.15))[2], 0), assert.equal(X.moods(X.toothed(5, 0.12, 0.22))[2], 2);
// a narrow walk is not a flat one
assert(X.forestWords([[0.5, 0.75], [1, 0.76], [1.5, 0.75], [2, 0.76], [2.5, 0.75]]).includes("very narrow") && X.forestWords(range(5).map((i) => [0.5 + i / 2, 0.75])).includes("one line"));
// the numbers that are said lead to the verdict that is said
assert(X.clockWords(10 ** 1.05, 100, 0.16).startsWith("Slow by about 11.2") && X.clockWords(10 ** 1.05, 100, 0.16).includes("Make the clock better"));
for (let a = 0; a <= 5.56; a += 0.04) for (let b = -6; b <= 2; b += 0.05) for (const allowed of [0.05, 0.16, 0.7]) assert(X.clockDigits(10 ** b, 10 ** a, allowed) < 15);
assert.equal(X.gapWords(X.families.outing.gap(X.screwAt(0.45), 0.7)), "0");
assert.equal(X.gapWords(X.families.clock.gap(1, 3.1)), "just under 2"), assert.equal(X.gapWords(X.families.clock.upTo(1, 10)), "2.000"), assert.equal(X.gapWords(X.families.clock.ever(1)), "2.000");
{
  const [k] = X.sail(X.channels.bent, [0, 0], -1, 8);
  assert(k === 7 && X.tackWords(X.channels.bent, k, 0, -1).includes("about 0.05 miles sailed, 0.035 miles to the north (7 steps)."));
}
// the numbers in the assignments: lists for the error 1/5, and the records of the golden number
{
  let c = Array(11).fill(1);
  for (let k = 0; k < 10; k++) c = c.map((v, i) => (c[i - 1] ?? 0) + v + (c[i + 1] ?? 0));
  assert.equal(c.reduce((a, b) => a + b), 457795);
  const F = [0, 1, 1], phi = (1 + Math.sqrt(5)) / 2;
  for (let m = 1; m < 20; m++) (F[m + 2] = F[m + 1] + F[m]), assert(Math.abs(F[m] * phi - F[m + 1] - (-1) ** (m + 1) * phi ** -m) < 1e-9 && F[m] * F[m + 2] - F[m + 1] ** 2 === (-1) ** (m + 1));
}
// the screw
for (const [k, f] of Object.entries(X.families)) for (const z of [1, 0.3, 0.02, 0.001]) for (const T of [0.5, 10]) {
  const place = k === "clock" ? (z, t) => [Math.cos((1 - z) * t), Math.sin((1 - z) * t)] : (z, t) => [z ? (t <= z ? t / z : Math.max(0, 2 - t / z)) : 0, 0];
  const times = [...range(5001).map((i) => (i * T) / 5000), Math.min(z, T)], gaps = times.map((t) => Math.hypot(...place(z, t).map((v, i) => v - place(0, t)[i])));
  gaps.forEach((g, i) => close(g, f.gap(z, times[i]), 1e-9));
  close(Math.max(...gaps), f.upTo(z, T), 1e-3);
}
for (const f of Object.values(X.families)) assert.deepEqual([f.gap(0, 0), f.gap(0, 3), f.upTo(0, 10), f.ever(0)], [0, 0, 0, 0]);
assert(X.families.clock.times(1).some((t) => t > 6 && X.families.clock.gap(1, t) < 1e-12) && X.families.clock.times(1).some((t) => X.families.clock.gap(1, t) === 2));
for (let v = 0; v <= 3; v += 0.05) for (const f of Object.values(X.families)) {
  const times = f.times(X.screwAt(v));
  assert(times.every((t, i) => t >= 0 && t <= 10 && (!i || t >= times[i - 1])));
}
// a line without length, and one that begins with a corner said twice
close(X.shortest({ person: [[0, 0], [0, 0]], dog: [[3, 0], [3, 0]] }), 3);
assert.deepEqual([0, 0.5, 1].map((s) => X.along([[1, 1], [1, 1], [3, 1], [3, 1]], s)), [[1, 1], [2, 1], [3, 1]]);
assert(!/percent|at the end/.test(X.shareWords(0.996)) && X.shareWords(1) === "at the end of the way");
// a very narrow channel, and one in which nobody gets on
assert.equal(X.fewest({ half: 1 / 200, mid: () => 0 }), 100), assert.equal(X.fewest({ half: 1 / 400, mid: () => 0 }), Infinity);
// a tiny walk has the same shape as a large one
{
  const P = [[-0.4, 0], [0.4, 0], [2, 0.5], [0, 1], [-2, 0.4]], Q = P.map((p) => p.map((v) => 0.5 + 1.1e-9 * v));
  close(X.narrowest(P).width, 1), close(X.needed(Q), X.needed(P), 1e-5), assert(X.forestWords(Q).includes("6.626"));
}
// opposite hands: not a day too early, and no 2.000 before
assert(!X.clockWords(1, 21599, 1).includes("opposite") && X.clockWords(1, 21600, 1).includes("opposite") && X.clockWords(10 ** 1.25, 10 ** 3.08, 0.5).includes("just under 2,"));
for (let a = 0; a <= 278; a++) for (let b = 0; b <= 160; b++) {
  const r = 10 ** (b * 0.05 - 6), T = 10 ** (a * 0.02), said = X.clockWords(r, T, 0.1);
  assert(said.includes("have been opposite") === X.opposite(r, T) && (X.opposite(r, T) || !/ 2\.0+,/.test(said)), said);
}
// the staircase and the diagonal, walked evenly
for (const n of [1, 2, 7]) {
  const stairs = range(n).flatMap((i) => [[i / n, i / n], [(i + 1) / n, i / n]]).concat([[1, 1]]), most = Math.max(...range(28001).map((k) => ((p, t) => Math.hypot(p[0] - t, p[1] - t))(X.along(stairs, k / 28000), k / 28000)));
  close(most, Math.SQRT2 / (2 * n), 1e-9);
}
// a report that is good so far can always be finished, and one of the two next answers is good
X.walks.forEach((w) => {
  const good = (a) => X.errorOf(w, a) <= 0.125 + 1e-9;
  let now = [[]];
  for (let k = 0; k < 7; k++) {
    now.forEach((a) => assert(good([...a, true]) || good([...a, false])));
    now = now.flatMap((a) => [[...a, true], [...a, false]]).filter(good);
  }
});
// roots; the peak of the best imitation
for (let k = 0; k < 2000; k++) {
  const s = rnd(), t = rnd(), c = rnd() / 50;
  assert(Math.abs(Math.sqrt(s + c) - Math.sqrt(t + c)) <= Math.sqrt(Math.abs(s - t)) + 1e-12);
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
// several best imitations of one peak
for (const c of [-0.075, 0, 0.05, 0.075]) close(Math.max(...range(4001).map((i) => Math.abs(i / 4000 - 0.5)).map((r) => Math.abs(Math.max(c, 0.125 - r) - Math.max(0, 0.2 - 4 * r)))), 0.075, 1e-12);
console.log("all numbers hold");
