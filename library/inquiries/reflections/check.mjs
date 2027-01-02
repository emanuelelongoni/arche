// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = (n) => (seed = (seed * 48271) % 2147483647) % n, any = (l) => l[rnd(l.length)], sum = (l) => l.reduce((a, b) => a + b, 0), sort = (l) => String([...l].sort((a, b) => a - b));
const same = (nb, x, most) => { const p = [0, 1, 2, 3].map(() => X.play(nb, x, any, most)); if (!p[0]) return assert(p.every((q) => !q)), null; for (const q of p) assert.equal(String(q.end), String(p[0].end)), assert.equal(sort(q.pressed), sort(p[0].pressed)); return p[0]; };
// rows
const ways = (nb, x) => { const l = X.bad(x); return l.length ? sum(l.map((v) => ways(nb, X.press(nb, x, v)))) : 1; };
assert.equal(ways(X.row(3), [-1, -1, -1]), 16), assert.equal(String(same(X.row(3), [-1, -1, -1]).end), "1,1,1"), assert.equal(same(X.row(3), [-1, -1, -1]).pressed.length, 6);
{ let x = [-1, -1, -1]; const l = []; for (const v of [0, 1, 0, 2, 1, 0]) assert(x[v] < 0), (x = X.press(X.row(3), x, v)), l.push(String(x)); assert.deepEqual(l, ["1,-2,-1", "-1,2,-3", "1,1,-3", "1,-2,3", "-1,2,1", "1,1,1"]); }
for (let c = 0; c < 2000; c++) {
  const x = Array.from({ length: 1 + rnd(6) }, () => rnd(13) - 6), h = X.heights(x), p = same(X.row(x.length), x);
  assert.equal(p.pressed.length, X.wrongPairs(h));
  assert.equal(sort(p.pressed), sort(h.flatMap((a, j) => h.slice(j + 1).flatMap((b) => (b < a ? [b - a] : [])))));
}
assert.equal(same(X.row(4), [3, -4, 1, -2]).pressed.length, 7), assert.equal(sort(same(X.row(4), [-1, -1, -1, -1]).pressed), sort([-1, -1, -1, -1, -2, -2, -2, -3, -3, -4]));
{ const words = (x) => { const l = X.bad(x); return l.length ? l.flatMap((v) => words(X.press(X.row(3), x, v)).map((w) => v + 1 + w)) : [""]; }, half = ["121321", "123121", "123212", "132132", "132312", "212321", "213213", "213231"]; assert.deepEqual(words([-1, -1, -1]).sort(), [...half, ...half.map((w) => [...w].map((c) => 4 - c).join(""))].sort()); }
// rings
for (let c = 0; c < 1500; c++) {
  const m = 3 + rnd(4), x = Array.from({ length: m }, () => rnd(11) - 5), s = sum(x);
  if (s <= 0) { assert.equal(X.play(X.ring(m), x, any, 300) === null, x.some((a) => a)); continue; }
  const p = same(X.ring(m), x);
  assert.equal(p.pressed.length, X.wrongFamilies(x));
  if (s === 1) assert.equal(p.end.indexOf(1), ((sum(x.map((a, i) => i * a)) % m) + m) % m);
}
assert.equal(same(X.ring(5), [-1, 2, -1, 2, -1]).pressed.length, 7), assert.equal(same(X.ring(5), [3, -4, 2, 1, -1]).end.indexOf(1), 4);
// the pictures of the heights: a press moves only the heights that it exchanges
for (const kind of ["row", "ring"]) for (let c = 0; c < 400; c++) {
  const m = 5, x = Array.from({ length: m }, () => rnd(9) - 5), v = any(X.bad(x).concat(X.bad(x).length ? [] : [0])), all = (x, b) => (kind === "row" ? X.heights(x).map((h) => h + b) : [0, 1, 2].flatMap((r) => X.heights(x).slice(0, m).map((h) => h + b + r * sum(x)))), was = all(x, 0), now = all(X.press(X[kind](m), x, v), X.lift(kind, m, v, x[v]));
  const want = [...was];
  for (let i = v; i + 1 < was.length; i += m) [want[i], want[i + 1]] = [want[i + 1], want[i]];
  if (kind === "ring" && v === m - 1) want[0] = was[0] - x[v], want[want.length - 1] = was.at(-1) + x[v];
  assert.deepEqual(now.map((a) => a + 0), want.map((a) => a + 0));
}
// two numbers in the plane, and the drawing of the six
for (const [name, [x, y]] of X.orders) { const h = { a: 0, b: x, c: x + y }; assert.equal(["a", "b", "c"].sort((p, q) => h[p] - h[q]).join(" < "), name); }
for (const k of X.six) { k.P.forEach(([, , w], v) => assert.equal(2 * w, sum(X.beside(k, v)))); }
assert.equal(X.planeSay([-1, -1]), "Counted from the first one, the heights are 0, −1, −2. 3 walls separate the point from home.");
// the park
const list = X.rooms(X.walls, [[0, 0], [640, 0], [640, 440], [0, 440]]);
assert.equal(new Set(list.map((r) => r.sign)).size, list.length);
for (const a of list) for (const b of list) if (a !== b) assert(list.some((r) => X.differ(r.sign, a.sign) === 1 && X.differ(r.sign, b.sign) === X.differ(a.sign, b.sign) - 1), "a good door in every room");
for (const a in X.bent.doors) for (const b of X.bent.doors[a]) assert.equal(X.differ(X.bent.signs[a], X.bent.signs[b]), 1), assert(X.bent.doors[b].includes(a));
// mirrors: the number of walls falls by one, and the formula of the task
for (let c = 0; c < 2000; c++) {
  let t = [rnd(9001) / 1000 - 4.5003, rnd(9001) / 1000 - 4.5003]; t.push(1 - t[0] - t[1]);
  const f = sum(t.map((x) => Math.abs(Math.floor(x))));
  let k = 0;
  for (; t.some((x) => x < 0); k++) { const w = X.between(t); assert.equal(w, f - k), (t = X.fold(t, any(X.bad(t)))); assert.equal(X.between(t), w - 1); }
  assert.equal(k, f);
}
assert.equal(X.between([-2.5, 7.2, -3.7]), 14);
for (let k = 0; k < 9; k++) { let c = 0; for (let a = -k - 1; a <= k + 1; a++) for (let b = -k - 1; b <= k + 1; b++) for (const s of [0, -1]) c += Math.abs(a) + Math.abs(b) + Math.abs(s - a - b) === k; assert.equal(c, k ? 3 * k : 1); }
assert.deepEqual([[0.2, 0.3, 0.5], [0, 0.5, 0.5], [-1 / 276, 0.5, 0.5 + 1 / 276]].map((t) => X.foldSay(t, 0).split(".")[0]), ["The point is at home", "The point is on the edge of home", "1 wall between the point and home"]);
assert.deepEqual([-1 / 276, 0, 1 / 276, -0.75, 3.3].map(X.distance), ["a little less than 0", "0", "a little more than 0", "−0.75", "3.30"]);
assert.equal(X.view([[320, 240], [400, 100]]), "0 0 640 480"), assert.equal(X.view([[226.36, 579.14]]), "-164.2 -123.1 968.4 726.3");
// arms
const ones = (...a) => { const p = same(X.arms(...a), X.arms(...a).map(() => -1), 1500); return p && p.pressed.length; };
assert.deepEqual([[1, 1, 1], [1, 1, 3], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [2, 2, 2], [1, 3, 3]].map((a) => ones(...a)), [12, 30, 36, 63, 120, null, null, null]);
const weights = (nb, d) => nb.forEach((l, v) => assert.equal(2 * d[v], sum(l.map((u) => d[u]))));
weights(X.arms(1, 2, 5), [6, 3, 4, 2, 5, 4, 3, 2, 1]), weights(X.arms(1, 3, 3), [4, 2, 3, 2, 1, 3, 2, 1]), weights(X.arms(2, 2, 2), [3, 2, 1, 2, 1, 2, 1]), weights(X.arms(1, 1, 1, 1), [2, 1, 1, 1, 1]);
{ const good = []; for (let p = 1; p < 60; p++) for (let q = p; q < 60; q++) for (let r = q; r < 60; r++) if ((q + 1) * (r + 1) + (p + 1) * (r + 1) + (p + 1) * (q + 1) === (p + 1) * (q + 1) * (r + 1)) good.push([p, q, r].join()); assert.deepEqual(good, ["1,2,5", "1,3,3", "2,2,2"]); }
for (const a of [[1, 1, 4], [1, 2, 2], [1, 2, 3], [1, 2, 4]]) for (let c = 0; c < 60; c++) assert(same(X.arms(...a), X.arms(...a).map(() => rnd(9) - 4)));
// the hidden numbers
for (let c = 0; c < 300; c++) {
  const nb = X.arms(1, 2, 4), y = nb.map(() => rnd(15) - 7), game = (y) => y.map((a, v) => 2 * a - sum(nb[v].map((u) => y[u]))), Q = (y) => sum(y.map((a, v) => a * a - (a * sum(nb[v].map((u) => y[u]))) / 2)), x = game(y), v = rnd(8), z = y.map((a, i) => (i === v ? a - x[v] : a));
  assert.deepEqual(game(z).map((a) => a + 0), X.press(nb, x, v).map((a) => a + 0)), assert.equal(Q(z), Q(y)), assert.equal(2 * Q(y), sum(x.map((a, i) => a * y[i])));
  const [m, a, b1, b2, c1, c2, c3, c4] = y, near = (p, l) => sum(l.map((q, i) => ((i + 2) / (2 * (i + 1))) * (q - ((i + 1) / (i + 2)) * (l[i + 1] ?? m)) ** 2));
  assert(Math.abs(near(1, [a]) + near(2, [b2, b1]) + near(4, [c4, c3, c2, c1]) + (m * m) / 60 - Q(y)) < 1e-6);
}
// pancakes
const all = (n) => (n ? all(n - 1).flatMap((s) => [...s, 0].map((_, i) => [...s.slice(0, i), n, ...s.slice(i)])) : [[]]);
const cook = (s) => { let c = 0; for (let m = s.length; m > 1; m--) { const i = s.indexOf(m); if (i === m - 1) continue; if (i) (s = X.turn(s, i + 1)), c++; (s = X.turn(s, m)), c++; } assert(X.sorted(s)); return c; };
for (let m = 2; m <= 6; m++) { let most = 0; for (const s of all(m)) { const g = X.gaps(s).length; assert.equal(g === 0, X.sorted(s)); for (let k = 2; k <= m; k++) assert(Math.abs(X.gaps(X.turn(s, k)).length - g) <= 1); assert(X.fewest(s) >= g), (most = Math.max(most, cook(s))); } assert(most <= 2 * m - 3); }
const g = (s) => X.gaps(s).length;
assert.deepEqual([2, 3, 4].map((k) => g(X.turn([4, 2, 1, 3], k))), [4, 2, 2]), assert.equal(X.fewest([4, 2, 1, 3]), 3), assert.equal(X.fewest([1, 2, 4, 3]), 3), assert.deepEqual([2, 3, 4].map((k) => String(X.turn([1, 2, 4, 3], k))), ["2,1,4,3", "4,2,1,3", "3,4,2,1"]), assert([2, 3, 4].every((k) => g(X.turn([1, 2, 4, 3], k)) >= 2));
assert.equal(cook([2, 4, 3, 1]), 5), assert.equal(X.fewest([2, 4, 3, 1]), 3), assert.equal(g([2, 4, 3, 1]), 3);
console.log("stacks of the piece:", X.stacks.map((s) => `${s.join("")}: gaps ${g(s)}, turns ${X.fewest(s)}`).join("; "));
// the shelf
const moves = (s) => s.flatMap((a, i) => { const t = s.filter((_, j) => j !== i); return [...t, 0].map((_, k) => [...t.slice(0, k), a, ...t.slice(k)]); });
const rising = (s) => { const l = s.map(() => 1); s.forEach((a, i) => s.slice(0, i).forEach((b, j) => b < a && (l[i] = Math.max(l[i], l[j] + 1)))); return Math.max(...l); };
{ const m = 5, far = new Map([["1,2,3,4,5", 0]]); let now = [[1, 2, 3, 4, 5]]; for (let k = 1; now.length; k++) now = now.flatMap(moves).filter((t) => !far.has(String(t)) && far.set(String(t), k)); assert.equal(far.size, 120); for (const [s, d] of far) assert.equal(d, m - rising(s.split(",").map(Number))); }
// votes
{ const run = (a, b, c) => (a > 3 || b > 2 || c > 1 || a < b || b < c ? 0 : a + b + c === 6 ? 1 : run(a + 1, b, c) + run(a, b + 1, c) + run(a, b, c + 1)); assert.equal(run(0, 0, 0), 16); }
{ // the pairs of the proof: exchange two names up to the last moment when A = B or B = C, with the vote that led to it
  const lines = []; const go = (s, w) => { if (String(s) === "5,3,1") lines.push(w); for (const i of [0, 1, 2]) if (s[i] < [5, 3, 1][i]) go(s.map((a, j) => a + (i === j)), [...w, i]); };
  for (const b of X.orders.length ? [[2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1], [1, 0, 2], [0, 1, 2]] : []) if (b[2] <= 1) go(b, [b]);
  const states = ([b, ...w]) => w.reduce((l, i) => [...l, l.at(-1).map((a, j) => a + (i === j))], [b]), flip = (c) => { const l = states(c), t = l.findLastIndex(([a, b, c]) => a === b || b === c); if (t < 0) return null; const [p, q] = l[t][0] === l[t][1] ? [0, 1] : [1, 2], f = (i) => (i === p ? q : i === q ? p : i); return [[0, 1, 2].map((i) => c[0][f(i)]), ...c.slice(1, t + 1).map(f), ...c.slice(t + 1)]; };
  assert.equal(lines.length, 116); const keys = new Set(lines.map(String)); let alone = 0;
  for (const c of lines) { const d = flip(c); if (!d) { alone++, assert.equal(String(c[0]), "2,1,0"); continue; } assert(keys.has(String(d))), assert.notEqual(String(d), String(c)), assert.equal(String(flip(d)), String(c)); }
  assert.equal(alone, 16);
}
console.log("reflections: all right");
