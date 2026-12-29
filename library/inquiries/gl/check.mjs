// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n), r3 = () => rnd() * 6 - 3;

// stars: the slider reaches the right turn, and only there all nine are home
for (let i = 0; i < 9; i++) {
  const { m, phi } = X.wanting(i, X.lost), want = Math.round(phi / 2) * 2;
  const right = X.mul(X.turn(X.chart[i], (phi * Math.PI) / 180), m);
  assert.equal(X.home(right), 9);
  right.forEach((row, a) => row.forEach((x, b) => close(x, a === b ? 1 : 0, 1e-6)));
  let full = 0;
  for (let d = 0; d < 360; d += 2) full += X.home(X.mul(X.turn(X.chart[i], ((d + phi - want) * Math.PI) / 180), m)) === 9;
  assert(full === 1, `star ${i}: ${full}`);
  assert(want !== 0, `star ${i} opens on the answer`);
}
// two stars near each other: the error grows like 1/sin
close(1 / Math.sin((2 * Math.PI) / 180), 28.65, 0.01);
// asking
for (const g of X.hidden) {
  assert(X.det2(g) !== 0);
  for (let x = -2; x <= 2; x++) for (let y = -2; y <= 2; y++) assert(X.on(g, [x, y]).every((c) => Math.abs(c) <= 6));
  assert(X.on(g, X.wish).every((c) => Math.abs(c) <= 6));
}
// cards
for (let k = 0; k < 20; k++) {
  const f = X.renaming(rnd);
  for (let i = 0; i < 27; i++) for (let j = 0; j < 27; j++) if (i !== j) assert.equal(f[X.third(i, j)], X.third(f[i], f[j]));
  let asked = [], sizes = [];
  while (X.follows(asked).size < 27) {
    let c;
    do c = int(27);
    while (X.follows(asked).has(c));
    asked = [...asked, c];
    sizes.push(X.follows(asked).size);
  }
  assert.deepEqual(sizes, [1, 3, 9, 27]);
}
assert.equal(81 * 80 * 78 * 72 * 54, 1965150720);
assert.equal(12 * 11 * 10 * 9 * 8, 95040);
// random arrows
assert(X.expected(50) < 1.607 && X.expected(50) > 1.6066);
{
  const list = X.range(6000).map(() => X.extra(12, rnd));
  close(list.reduce((s, x) => s + x, 0) / 6000, X.expected(12), 0.07);
  close(list.filter((x) => !x).length / 6000, 0.289, 0.02);
  for (const k of [1, 2, 3]) assert(list.filter((x) => x > k).length / 6000 < 2 ** -k);
}
// five lines over the field with four elements 0, 1, 2 = w, 3 = w + 1
{
  const m4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], reps = [[1, 0], [0, 1], [1, 1], [1, 2], [1, 3]];
  const lineOf = ([x, y]) => reps.findIndex(([a, b]) => m4[x][b] === m4[y][a]), perms = new Set();
  for (let i = 0; i < 256; i++) {
    const [a, b, c, d] = [i & 3, (i >> 2) & 3, (i >> 4) & 3, i >> 6];
    if ((m4[a][d] ^ m4[b][c]) === 0) continue;
    perms.add(reps.map(([x, y]) => lineOf([m4[a][x] ^ m4[b][y], m4[c][x] ^ m4[d][y]])).join(""));
  }
  assert.equal(perms.size, 60);
  for (const p of perms) assert.equal(X.range(5).reduce((s, i) => s + X.range(i).filter((j) => p[j] > p[i]).length, 0) % 2, 0);
  const swap = [0, 1, 3, 2], frob = reps.map(([x, y]) => lineOf([swap[x], swap[y]])).join("");
  assert(!perms.has(frob) && frob === "01243");
}
// the piece: three lines may go anywhere, the last two follow, and the way is even; the exchange is odd
{
  const odd = (p) => X.range(5).reduce((s, i) => s + X.range(i).filter((j) => p[j] > p[i]).length, 0) % 2;
  assert.equal(X.fiveWays.size, 120);
  let n = 0;
  for (const a of X.range(5)) for (const b of X.range(5)) for (const d of X.range(5)) if (a !== b && a !== d && b !== d) {
    const w = X.lastTwo([a, b, d]);
    assert(!odd(w) && X.fiveWays.get([...w.slice(0, 3), w[4], w[3]].join("")).swap);
    n++;
  }
  assert.equal(n, 60);
}
// the three pairs with the same five numbers
{
  const A = [[1, 0], [0, 2]], five = (B) => [X.trace(A), X.det2(A), X.trace(B), X.det2(B), X.trace(X.mul(A, B))].join();
  assert(five([[1, 1], [0, 1]]) === "3,2,2,1,3" && five([[1, 0], [1, 1]]) === "3,2,2,1,3" && five([[1, 0], [0, 1]]) === "3,2,2,1,3");
}
assert(1 / 1.60670 > 0.5 && (4 / 3) / 1.60669 > 0.8);
// keyhole
for (const room of X.rooms) {
  const s = X.shown(room, 12), all = X.rules.filter((r) => X.fits(s.slice(0, 4), ...r));
  assert(all.length && !X.fits(s.slice(0, 3), 0, 0) && room.p >= -3 && room.p <= 3);
  for (const r of all) assert(X.fits(s, ...r));
  assert(s.slice(0, 7).every((x) => Math.abs(x) < 10000));
}
for (let k = 0; k < 200; k++) {
  const [a, b, p, q] = X.range(4).map(() => int(9) - 4), s = X.shown({ a: [a, b], p, q }, 4), D = s[1] ** 2 - s[0] * s[2];
  if (D) close((s[1] * s[2] - s[0] * s[3]) / D, p), close((s[1] * s[3] - s[2] ** 2) / D, q);
}
{
  const s = X.shown({ a: [0, 1], p: 1, q: 1 }, 40).map((x) => x * x);
  for (let k = 0; k < 37; k++) assert.equal(s[k + 3], 2 * s[k + 2] + 2 * s[k + 1] - s[k]);
}
// the film
assert.deepEqual(X.on([[1, -1], [1, 1]], [1, 1]), [0, 2]);
assert.deepEqual(X.on([[1, -1], [1, 1]], [0, 2]), [-2, 2]);
// three slides: exact, and on squares none is lost and all stay in the picture
for (const deg of [15, 30, 45, 60, 90]) {
  const a = (deg * Math.PI) / 180, t = Math.tan(a / 2), s = Math.sin(a), row = [[1, -t], [0, 1]], g = X.mul(X.mul(row, [[1, 0], [s, 1]]), row);
  [[Math.cos(a), -s], [s, Math.cos(a)]].forEach((r, i) => r.forEach((x, j) => close(g[i][j], x)));
  let list = X.squares;
  for (let k = 0; k < 3; k++) {
    list = X.slid(list, k, a);
    assert.equal(new Set(list.map(String)).size, 441);
    assert(list.flat().every((x) => Math.abs(x) <= 20.8), `out of the picture at ${deg}`);
  }
  assert(!/NaN|undefined/.test(X.slideWords(3, a, list)));
  if (deg === 90) assert(X.squares.every(([x, y], i) => list[i][0] === -y && list[i][1] === x));
}
// pairs: five numbers know every word, det(AB − BA), the mirror triple
for (let k = 0; k < 60; k++) {
  const { list, odd } = X.threeRooms(rnd), [A, B] = list[(odd + 1) % 3], other = list[(odd + 2) % 3];
  const t = X.trace(A), d = X.det2(A), s = X.trace(B), e = X.det2(B), AB = X.mul(A, B), BA = X.mul(B, A), m = X.trace(AB), f = X.five(t, d, s, e, m);
  for (let j = 0; j < 20; j++) {
    const w = X.range(1 + int(8)).map(() => "AB"[int(2)]).join("");
    assert.equal(X.value(w, [A, B]), X.value(w, other));
    assert.equal(X.value(w, [A, B]), f(w));
  }
  assert.notEqual(X.value("AB", list[odd]), m);
  assert.equal(X.trace(list[odd][0]), t);
  assert.equal(X.trace(list[odd][1]), s);
  const C = AB.map((r, i) => r.map((x, j) => x - BA[i][j])), delta = 4 * d * e - t * t * e - s * s * d - m * m + t * s * m;
  assert.equal(X.det2(C), delta);
  assert.equal(X.value("AABB", [A, B]) - X.value("ABAB", [A, B]), delta);
}
for (let k = 0; k < 50; k++) {
  const [A, B, C] = X.range(3).map(() => [[r3(), r3()], [r3(), r3()]]), T = (...l) => X.trace(l.reduce(X.mul));
  close(T(A, B, C) + T(A, C, B), T(C) * T(A, B) + T(B) * T(A, C) + T(A) * (T(B, C) - T(B) * T(C)), 1e-8);
}
