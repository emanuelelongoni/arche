// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-6) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const sum = (x) => x.reduce((s, v) => s + v, 0), run = (n) => Array.from({ length: n }, (_, i) => i);
const mul = (a, b) => a.map((r) => b[0].map((_, j) => sum(r.map((v, k) => v * b[k][j]))));

// Glasses: twelve moves for eight, from any beginning; which numbers can be reached from one full glass.
{ let x = [5, 1, 0, 2, 7, 7, 3, 1]; for (const d of [1, 2, 4]) for (const i of run(8)) if (!(i & d)) x = X.share(x, i, i | d); assert(x.every((v) => v === 26 / 8)); }
{ let x = [1, 0, 0]; for (let k = 0; k < 40; k++) { const i = x.indexOf(Math.max(...x)), j = x.indexOf(Math.min(...x)), S = X.squares(x), y = X.share(x, i, j); near(S - X.squares(y), (x[i] - x[j]) ** 2 / 2); assert(X.squares(y) <= S * (1 - 1 / 6) + 1e-15); x = y; assert(Math.max(...x) > Math.min(...x)); } }

// Three glasses never become equal, counted without rounding, however long one shares.
{ let a = [1n, 0n, 0n]; const d = X.dice(4); for (let k = 0; k < 300; k++) { const i = Math.floor(3 * d()); a = X.pour(a, i, (i + 1) % 3); assert(!a.every((v) => v === a[0])); } }
for (const N of [1, 2, 3, 7]) { let c = 0, q = 1; for (let k = 0; k < N; k++) { c += q; q *= (2 * k + 1) / (2 * k + 2); } near(c, 2 * N * q); near(c / (2 * N), X.exchange(N)); }

// Stairs: what can be reached by moves of one unit is what lies below the stairs.
{
  const key = (x) => [...x].sort((a, b) => b - a).join(), seen = new Set([key(X.START)]), todo = [X.START];
  while (todo.length) { const x = todo.pop(); for (const i of run(4)) for (const j of run(4)) { const y = X.flow(x, i, j); if (!seen.has(key(y))) { seen.add(key(y)); todo.push(y); } } }
  for (const a of run(13)) for (const b of run(13 - a)) for (const c of run(13 - a - b)) { const z = [a, b, c, 12 - a - b - c]; assert.equal(seen.has(key(z)), X.below(z, X.START)); }
  assert.deepEqual(X.GOALS.map((g) => X.below(g, X.START)), [true, false, true]);
  const T = [[4, 2, 0], [3, 3, 0], [4, 1, 1], [2, 2, 2]]; assert.deepEqual(T.map((a) => T.filter((b) => X.below(b, a)).length), [4, 2, 2, 1]);
}

// Hot and cold.
for (const n of [1, 2, 3, 5, 12]) { const t = X.table(n)[n].slice(1); near(X.mean(t), X.exchange(n)); let c = 0, p = 0.5 ** (2 * n - 1); for (let h = 0; h <= 2 * n - 1; h++) { if (h >= n) c += p; p *= (2 * n - 1 - h) / (h + 1); } near(t[n - 1], c); }
near(X.exchange(2), 3 / 8); near(X.exchange(3), 5 / 16); near(X.exchange(100), 0.0563, 1e-3); near(X.exchange(400) * Math.sqrt(400 * Math.PI), 1, 1e-3);
for (const [n, most] of [[2, 9], [3, 7]]) {
  let level = new Map([[JSON.stringify([Array(n).fill(1), Array(n).fill(0)]), 1]]), low = 1;
  for (let k = 0; k < most; k++) {
    const next = new Map();
    for (const s of level.keys()) { const [h, c] = JSON.parse(s), x = [...h, ...c]; low = Math.min(low, X.mean(h)); for (const i of run(2 * n)) for (const j of run(i)) if (x[i] !== x[j]) { const y = X.share(x, i, j), z = [y.slice(0, n).sort(), y.slice(n).sort()]; next.set(JSON.stringify(z), 1); } }
    level = next;
  }
  for (const s of level.keys()) low = Math.min(low, X.mean(JSON.parse(s)[0]));
  assert(low >= X.exchange(n) - 1e-12, `${n}: ${low}`);
}
near((1 + 1 / 1e6) ** -1e6, 1 / Math.E, 1e-5);

// By chance.
{ const x = [3, 0, 1, 7, 2], S = X.squares(x), l = []; for (const i of run(5)) for (const j of run(i)) l.push(X.squares(X.share(x, i, j))); near(X.mean(l), S * (1 - 1 / 4)); }
assert.equal(Math.ceil(Math.log(100) / -Math.log(1 - 1 / 99)), 454);
{
  const all = X.villages(5), e = X.eigen(X.laplace(10, all)); near(e[0].value, 0); assert(e[1].value > 1e-3 && e[1].value <= 2 / 5);
  for (const { value: v, vector: u } of e) mul(X.laplace(10, all), u.map((a) => [a])).forEach(([a], i) => near(a, v * u[i], 1e-9));
  const K = []; for (const i of run(7)) for (const j of run(i)) K.push([i, j]); near(X.slowest(7, K).value, 7); near(X.rate(7, K), 1 / 6);
  const big = X.villages(10); assert.equal(big.length, 91); assert(X.slowest(20, big).value <= 0.2); assert(X.rate(20, big) < 0.0011); near((1 - 0.0011) ** 100, 0.9, 0.01); near((18 / 19) ** 100, 0.0045, 0.01);
  const b = X.best(10, all); assert(b > X.rate(10, all)); console.log("best new street", X.half(10, all).toFixed(0), "to", (Math.log(2) / -Math.log(1 - b)).toFixed(0));
  for (const i of run(10)) for (const j of run(i)) if (!all.some(([a, c]) => (a === j && c === i))) { const r = X.rate(10, [...all, [j, i]]); if (r > b - 1e-12) console.log("  between", j + 1, "and", i + 1); }
}

// A crowd.
near(500 * Math.log2(1000), 4983, 1e-3); near(1000 * Math.log(1000), 6908, 1e-3); near(1000 ** (1 - 0.5 / Math.LN2), 7, 0.05);
for (const n of [100, 1000]) { const c = run(20).map((s) => X.evening(n, 5 + 7 * s, 10)), m = run(101).map((k) => X.mean(c.map((l) => l[k]))); console.log(n, "people, wrong hands after rounds 0..10:", run(11).map((r) => m[10 * r].toFixed(2)).join(" ")); m.forEach((w, k) => assert(w <= 0.5 * Math.sqrt(n * Math.exp(-k / 10)) + 0.02)); }

// Listening.
{
  const power = (a) => { let v = a.map((_, i) => a.map((_, j) => +(i === j))); for (let t = 0; t < 3000; t++) v = a.map((l) => v[0].map((_, j) => sum(l.map((k) => v[k][j])) / l.length)); return v; };
  const d = X.dice(3); let yes = 0;
  for (let k = 0; k < 400; k++) { const n = 5, a = run(n).map(() => { const l = run(n).filter(() => d() < 0.27); return l.length ? l : [Math.floor(n * d())]; }), v = power(a), same = v.every((r) => r.every((x, j) => Math.abs(x - v[0][j]) < 1e-6)); assert.equal(same, X.meet(a)); yes += same; }
  assert(yes > 50 && yes < 390);
  assert(X.meet(X.ASKS));
  const ring = (n, self) => run(n).map((i) => [...(self ? [i] : []), (i + 1) % n, (i + n - 1) % n]); assert.deepEqual([ring(4, 0), ring(4, 1), ring(5, 0)].map(X.meet), [false, true, true]);
}
// A small range is said as a range: with one more arrow the numbers stand on both sides of 19.65 after twelve evenings.
{ const a = X.ASKS.map((l, i) => (i === 2 ? [0, ...l] : l)); let x = X.FIRST; for (const _ of run(12)) x = X.listen(a, x); const s = X.sayListen(a, x, 12, -1); assert(s.includes("between $19.64$ and $19.69$"), s); near(sum(X.voices(a).map((v, i) => v * X.FIRST[i])), 1160 / 59); }
// Three people: exactly equal by some list if and only if one has the mean.
{ const can = (x, k) => x.every((v) => v === x[0]) || (k > 0 && [[0, 1], [0, 2], [1, 2]].some(([i, j]) => can(X.share(x, i, j), k - 1))); for (const a of run(6)) for (const b of run(6)) for (const c of run(6)) assert.equal(can([a, b, c], 6), [a, b, c].some((v) => 3 * v === a + b + c)); }
// Copying: the average time until one ancestor is left.
for (const n of [3, 8]) near(sum(run(n - 1).map((k) => (n * (n - 1)) / ((k + 2) * (k + 1)))), (n - 1) ** 2);

// Near ones.
{
  const end = (x) => X.groups(X.course(x).at(-1)); const steps = (x) => X.course(x).length - 1;
  assert.deepEqual(end([0, 1, 2, 3, 4]).length, 1); near(end([0, 1, 2, 3, 4])[0][0], 2); console.log("steps for five and six:", steps([0, 1, 2, 3, 4]), steps([0, 1, 2, 3, 4, 5]));
  const six = end([0, 1, 2, 3, 4, 5]); assert.deepEqual(six.map((g) => g[1]), [3, 3]); near(six[0][0], 1.67, 1e-2); near(six[1][0], 3.33, 1e-2);
  assert.equal(end(X.ROWS.four).length, 1); assert.equal(end(X.ROWS.three).length, 1); assert.equal(end([...X.ROWS.four, 2.25]).length, 2);
  for (const x of [[0, 1, 2]]) assert.equal(end(x).length, 1); assert(end([0, 0.9, 2]).length === 2 && end([0, 1.2, 2]).length === 2);
  near(sum(X.near([0, 1, 1.5])), 31 / 12);
  const d = X.dice(9); for (let k = 0; k < 300; k++) { const c = X.course(run(7).map(() => 5 * d())); for (let t = 1; t < c.length; t++) for (let i = 1; i < 7; i++) { assert(c[t][i] >= c[t][i - 1] - 1e-9); if (c[t - 1][i] - c[t - 1][i - 1] > 1.000001) assert(c[t][i] - c[t][i - 1] > 1); } const g = X.groups(c.at(-1)); g.forEach((v, i) => assert(!i || v[0] - g[i - 1][0] > 1)); }
}

// Every sentence of the pieces is made of numbers.
const said = [X.sayGlasses([1, 0, 0], 0, -1, false), X.sayGlasses([0.5, 0.5], 1, -1, true), X.sayGlasses([0.375, 0.1, 0], 3, 1), ...X.GOALS.map((g) => X.sayStairs(X.START, g, -1, 0)), X.sayStairs([3, 3, 3, 3], X.GOALS[0], -1, 4), X.sayHeat([25, 50], [75, 50], false, 4), X.sayHeat([100], [0], true, 0), X.sayVillages(10, X.villages(5), X.villages(5), -1), X.sayCrowd(100, X.evening(100, 3, 10), 0), X.sayCrowd(100, X.evening(100, 3, 10), 9), X.sayListen(X.ASKS, X.FIRST, 0, -1), X.sayListen(X.ASKS, [5, 5, 5, 5, 5], 80, -1), X.sayNear(X.ROWS.row, null), X.sayNear(X.ROWS.row, 5), X.sayNear(X.ROWS.row, 5.5), X.sayHeat([25, 56.25], [56.25, 62.5], false, 4), X.sayHeat([50], [50], false, 1), X.sayListen([[1], [0, 2], [1], [1, 4], [0, 3]], [20, 20, 20, 20, 20], 40, -1)];
said.forEach((s) => (console.log("  " + s), assert(!/NaN|undefined|Infinity/.test(s), s)));
