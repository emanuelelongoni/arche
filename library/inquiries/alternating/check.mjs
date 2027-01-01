// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const left = (a, b) => X.four(a, b), n3 = (p) => assert.deepEqual(X.shape(p), [3]);
const common = (a, b) => X.moved(a).filter((i) => b[i] !== i);
const all = (n) => (n === 1 ? [[0]] : all(n - 1).flatMap((p) => Array.from({ length: n }, (_, k) => [...p.slice(0, k), n - 1, ...p.slice(k)])));

// two rings that cross once: three beads, in the order crossing, before it on B, before it on A; how many arrangements
for (let m = 2; m < 8; m++) for (let n = 2; n < 8; n++) {
  const K = X.crossing(m, n), w = left(K.a, K.b);
  n3(w);
  assert.equal(w[0], K.B[n - 1]);
  assert.equal(w[K.B[n - 1]], K.A[m - 1]);
  assert.equal(X.count([K.a, K.b]), X.factorial(m + n - 1) / (m % 2 && n % 2 ? 2n : 1n), `${m} ${n}`);
}
assert.equal(X.factorial(13) / 2n, 3113510400n);

// one place in common; at most three times the overlap
for (let k = 0; k < 4000; k++) {
  const n = 5 + Math.floor(rnd() * 8), part = () => { let p = X.still(n); for (let i = 0; i < 1 + rnd() * 3; i++) p = X.after(X.ring(n, [Math.floor(rnd() * n), Math.floor(rnd() * n)].filter((x, j, l) => l.indexOf(x) === j)), p); return p; };
  const a = part(), b = part(), M = common(a, b).length;
  assert(X.moved(left(a, b)).length <= 3 * M);
  if (M === 1) n3(left(a, b));
  if (M === 1 && X.rings(a).length === 1 && X.rings(b).length === 1) assert.equal(X.shape(X.after(b, a))[0], X.moved(a).length + X.moved(b).length - 1);
}

// one shuffle: for every x of five, six or seven things that moves something, the choice of c in the text, and then a ring of three
for (const n of [5, 6, 7]) for (const x of all(n)) {
  const a = X.moved(x)[0];
  if (a === undefined) continue;
  const b = x[a], c = X.still(n).find((i) => ![a, b, x[b]].includes(i)), w = left(x, X.ring(n, [a, b, c]));
  assert(X.moved(w).length && X.moved(w).length <= 5);
  const s = X.shape(w).join(), rest = X.still(n).filter((i) => w[i] === i);
  let h;
  if (rest.length >= 2) h = [rest[0], rest[1], X.moved(w)[0]];
  else if (s === "5") h = X.rings(w)[0].slice(0, 3);
  else (assert.equal(s, "2,2"), assert.equal(n, 5), (h = [...X.rings(w)[0], rest[0]]));
  n3(left(w, X.ring(n, h)));
}
assert.deepEqual(left(X.ring(5, [0, 1, 2, 3, 4]), X.ring(5, [0, 1, 2])), X.ring(5, [1, 4, 2]));
assert.deepEqual(left(X.pairs(5).map((j, i) => (i === 4 ? 4 : j)), X.ring(5, [0, 1, 4])), X.ring(5, [0, 1, 4]));

// two full rings
for (const n of [1, 2, 3, 4, 5, 6, 7]) for (const p of all(n)) {
  if (X.odd(p)) continue;
  const c = X.fullRing(p), one = (q) => X.rings(q, true).length === 1;
  assert(one(c) && one(X.after(c, p)));
}
for (let k = 0; k < 200; k++) {
  const p = X.anyEven(52, rnd), c = X.fullRing(p);
  assert(X.shape(c)[0] === 52 && X.shape(X.after(c, p))[0] === 52);
}
// the riffles
assert.deepEqual(X.shape(X.inner(52)), [52]);
assert.equal(X.moved(X.outer(52)).length, 50);
assert(X.odd(X.inner(52)));
for (const n of [12, 52]) for (const s of [X.outer(n), X.inner(n)]) for (let i = 0; i < n; i++) assert.equal(s[i] + s[n - 1 - i], n - 1);
assert.equal(X.count([X.outer(52), X.inner(52)]), 2n ** 26n * X.factorial(26));
assert.equal(String(2n ** 26n * X.factorial(26)).length, 35);
assert.equal(String(X.factorial(52)).length, 68);
assert.equal(X.count([X.outer(12), X.inner(12)]), 7680n); // 2^6 times 120, as Diaconis, Graham and Kantor state for twelve cards

// two at random: a place that both leave alone
for (const n of [2, 3, 4, 5]) {
  const list = all(n), k = list.flatMap((a) => list.map((b) => a.some((x, i) => x === i && b[i] === i))).filter(Boolean).length / list.length ** 2;
  assert(k <= 1 / n + 1e-12 && k >= 1 / n - 1 / (2 * n * (n - 1)) - 1e-12);
}
{
  const p = [[0, 1, 2], [3, 4, 5, 6], [7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]].reduce((q, r) => X.after(X.ring(19, r), q), X.still(19));
  let q = X.still(19);
  for (let i = 0; i < 140; i++) q = X.after(p, q);
  assert.deepEqual(q, X.back(X.ring(19, [0, 1, 2])));
}

// small turns
const norm = (A) => X.size(X.angle(A));
for (let k = 0; k < 3000; k++) {
  const dir = () => { const v = [rnd() - 0.5, rnd() - 0.5, rnd() - 0.5], l = Math.hypot(...v); return v.map((x) => x / l); };
  const g = X.turn(dir(), 180 * rnd()), h = X.turn(dir(), 180 * rnd());
  assert(norm(X.fourTurns(g, h)) <= 2 * norm(g) * norm(h) + 1e-9);
}
const s = X.shrink(25, 25, 90).map((r) => r.angle);
near(s[1], 10.7, 0.05); near(s[2], 4.5, 0.05); near(s[3], 2, 0.05);
const ico = (Math.atan(2) * 180) / Math.PI;
near(ico, 63.4, 0.05);
for (const r of X.shrink(72, 72, ico)) near(r.angle, 72, 1e-6);
near(X.size(72), 1.18, 0.005);
near(2 * Math.sin(Math.PI / 5) ** 2, Math.sqrt(5) * Math.sin(Math.PI / 10));
// a half turn has an axis, too: it is left alone
for (let k = 0; k < 200; k++) {
  const l = X.shrink(180, 180, 1 + 88 * rnd(), 0)[0].axis, A = X.turn(l, 180), u = X.axis(A);
  near(Math.abs(u[0] * l[0] + u[1] * l[1] + u[2] * l[2]), 1);
}
assert(X.shrink(180, 180, 45, 1)[1].axis);
assert(X.factorial(13) / 2n <= 13n ** 9n && X.factorial(14) / 2n > 13n ** 9n);

// the four moves of two turns of the ball: the formula, and that below 60 degrees less is left; what the ball says
for (let a = 5; a <= 180; a += 5) for (let b = 5; b <= 180; b += 5) for (let c = 0; c <= 90; c += 5) {
  const list = X.shrink(a, b, c, 5), sin = (d) => Math.sin((d * Math.PI) / 180), w = (4 * Math.asin(Math.min(1, sin(a / 2) * sin(b / 2) * sin(c))) * 180) / Math.PI;
  near(list[1].angle, w > 180 ? 360 - w : w, 1e-5);
  const words = X.sayBall(list);
  if (a <= 60 && !words.startsWith("Now")) for (let k = 0; k < 5; k++) assert(list[k + 1].angle < list[k].angle && list[k + 1].angle > 0, `${a} ${b} ${c}`);
  const from = list.findIndex((r) => r.nothing); // where a step is called nothing, the turn before it says so too: the formula gives 0, and nothing stays nothing
  if (from > 0) assert(list.slice(from).every((r) => r.nothing && r.angle === 0)), near(X.angle(X.fourTurns(X.turn([0, 0, 1], a), X.turn(list[from - 1].axis, list[from - 1].angle))), 0, 1e-4);
  if (words.startsWith("Now")) assert(c === 0 || (c === 90 && (a === 180 || b === 180)) || a === 180 || b === 180, `${a} ${b} ${c}`);
}
// an axis that is missing in the picture is spoken of, and only then
for (const [a, b, c, some] of [[5, 5, 1, true], [5, 5, 0.001, true], [25, 25, 90, false], [25, 25, 0, false], [180, 180, 45, false], [5, 180, 90, false]]) assert.equal(X.sayMissing(X.shrink(a, b, c, 5)) !== "", some, `${a} ${b} ${c}`);
assert(X.shrink(61, 1, 90, 1)[1].angle > 1);
{ const l = X.shrink(180, 72, 90, 2); assert(l[1].angle > 1); }
// two uses in the hotel without end, seen on the rooms from -10 to 30: the numbers 0 and 1 stand on the rooms 2 and 3
{
  const x = (i) => (i < 0 ? i : i ^ 1), y = (i) => x(i - 2) + 2;
  assert.deepEqual(Array.from({ length: 41 }, (_, i) => i - 10).filter((i) => y(x(i)) !== i), [0, 1]);
}
// the uses that the machine counts make the shuffle that it shows
for (let k = 0; k < 200; k++) {
  const n = 7, x = X.any(n, rnd);
  let y = x, uses = [[true, X.still(n)]];
  for (let j = 0; j < 3; j++) { const h = X.ring(n, X.any(n, rnd).slice(0, 3)); y = X.four(y, h); uses = X.useAgain(uses, h); }
  assert.deepEqual(uses.reduce((p, [on, m]) => X.after(X.after(X.back(m), X.after(on ? x : X.back(x), m)), p), X.still(n)), y);
}
// six swaps, by hand
assert.deepEqual(X.rings(left(X.pairs(12), X.ring(12, [0, 1, 2]))), [[0, 3], [1, 2]]);
// the law of the smallest share, for the partners among 8 things: all products of the two riffles of 8 cards, a swap inside one pair of partners and an exchange of two pairs
{
  const n = 8, gens = [X.outer(n), X.inner(n), X.ring(n, [0, 7]), X.after(X.ring(n, [0, 1]), X.ring(n, [7, 6]))], G = new Map([[X.still(n).join(), X.still(n)]]);
  for (const g of G.values()) for (const h of gens) { const p = X.after(h, g); if (!G.has(p.join())) G.set(p.join(), p); }
  const least = Math.min(...[...G.values()].map((g) => X.moved(g).length).filter((k) => k)), small = [...G.values()].filter((g) => X.moved(g).length === least);
  assert.equal(G.size, 384);
  assert(least === 2 && least < n / 3);
  for (const x of small) for (const y of small) if (common(x, y).length < least / 3) assert.equal(X.moved(left(x, y)).length, 0);
}

// four things: only double swaps
for (const h of all(4)) if (!X.odd(h)) { const w = left(X.pairs(4), h); assert((X.shape(h)[0] === 3 ? ["2,2"] : ["", "2,2"]).includes(X.shape(w).join())); }
assert.equal(X.after([2, 3, 0, 1], X.pairs(4)).join(), "3,2,1,0");

// the grid
for (const [m, n] of [[2, 2], [2, 3], [3, 3], [3, 4]]) {
  const N = m * n, at = (i, j) => ((i + m) % m) * n + ((j + n) % n), R = (i) => X.ring(N, Array.from({ length: n }, (_, j) => at(i, j))), C = (j) => X.ring(N, Array.from({ length: m }, (_, i) => at(i, j)));
  assert.deepEqual(X.moved(left(R(0), C(1))).sort((a, b) => a - b), [at(0, 1), at(0, 0), at(-1, 1)].sort((a, b) => a - b));
  assert.equal(left(R(0), C(1)).join(), X.ring(N, [at(0, 1), at(-1, 1), at(0, 0)]).join()); // the crossing goes to its upper neighbour, that one to the left neighbour
  const g = [...Array(m).keys()].map(R).concat([...Array(n).keys()].map(C));
  assert.equal(X.count(g), X.factorial(N) / (m % 2 && n % 2 ? 2n : 1n));
}
// the cube: stickers as points, turned about the axes; R and U move those of their layer
{
  const st = [], r3 = [-1, 0, 1];
  for (const x of r3) for (const y of r3) for (const z of r3) [x, y, z].forEach((c, k) => c && st.push([x, y, z, k, c]));
  const key = (v) => v.join(), find = new Map(st.map((v, i) => [key(v), i]));
  const move = (test, f) => st.map((v, i) => { if (!test(v)) return i; const e = [0, 0, 0]; e[v[3]] = v[4]; const q = f(v.slice(0, 3)), d = f(e), k = d.findIndex((t) => t); return find.get(key([...q, k, d[k]])); });
  const no = (t) => (t === 0 ? 0 : t), Rm = move((v) => v[0] === 1, ([x, y, z]) => [x, no(z), no(-y)]), Um = move((v) => v[2] === 1, ([x, y, z]) => [no(y), no(-x), z]);
  const w = left(Rm, Um), cubes = (p, k) => new Set(X.moved(p).map((i) => st[i].slice(0, 3)).filter((v) => v.filter((t) => t).length === k).map(key)).size;
  const w3 = X.after(w, X.after(w, w));
  assert.deepEqual([cubes(w, 2), cubes(w, 3), cubes(w3, 2), cubes(w3, 1)], [3, 4, 0, 0]);
  assert(cubes(w3, 3) > 0);
}
// the slides
for (const p of [5, 7, 11]) {
  const f = (r, t) => X.still(p).map((i) => (r * i + t) % p);
  for (let r = 1; r < p; r++) for (let q = 1; q < p; q++) for (let t = 0; t < p; t++) { const w = left(f(r, t), f(q, 1)), d = (w[0] + p) % p; assert(w.every((j, i) => j === (i + d) % p)); }
}
assert.equal(X.sayUses(2n ** 55n).split(" ")[0], "36028797018963968"); assert(X.sayBall(X.shrink(5, 5, 0.001, 5)).includes("less than 0.1°"));
// the number of steps comes from the list, and a rounded input says so
assert.equal(X.sayBall(X.shrink(25, 25, 90)), "After six times about 0.2° are left."); assert(X.sayBall(X.shrink(25, 25, 90, 1)).startsWith("After one time "));
assert.deepEqual([45, 44.96, 44.999, 89.96, 0.05, 0].map(X.showInput), ["45°", "44.96°", "about 45°", "89.96°", "less than 0.1°", "0°"]);
// at the border the angles change slowly, and the numbers show it; for the icosahedron they do not change
{
  const slow = X.shrink(60, 5, 90, 5), same = X.shrink(72, 72, (Math.atan(2) * 180) / Math.PI, 5), shown = (l) => l.map((r) => X.showAngle(r.angle, r.nothing, X.places(l)));
  assert.equal(new Set(shown(slow)).size, 6); assert.equal(X.sayBall(slow), "After five times about 4.980° are left.");
  assert.deepEqual([...new Set(shown(same))], ["72.0°"]);
}
// five and six things: both shapes of w occur, by the choice of the text (a = 1, b = 2)
for (const n of [5, 6]) assert.equal(X.four(X.ring(n, [0, 1, 2, 3, 4]), X.ring(n, [0, 1, 3])).join(), X.ring(n, [0, 2, 4, 3, 1]).join());
{ const x = X.after(X.ring(5, [0, 1]), X.ring(5, [2, 3])); assert.equal(X.four(x, X.ring(5, [0, 1, 2])).join(), X.after(X.ring(5, [0, 3]), X.ring(5, [1, 2])).join()); }
// the slides: the push that is left, from the formula in the text
for (const p of [5, 7]) for (let r = 1; r < p; r++) for (let q = 1; q < p; q++) for (let s = 0; s < p; s++) for (let t = 0; t < p; t++) {
  const w = left(X.still(p).map((i) => (r * i + s) % p), X.still(p).map((i) => (q * i + t) % p));
  for (let i = 0; i < p; i++) assert((r * q * (w[i] - i) - (q - 1) * s - (1 - r) * t) % p === 0);
}
console.log("alternating: all numbers agree");
