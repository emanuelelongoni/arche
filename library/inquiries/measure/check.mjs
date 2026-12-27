// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const has = (p, q) => p.every((u) => q.some((v) => Math.hypot(u[0] - v[0], u[1] - v[1]) < 1e-9));

// the four pieces: they fill the square, keep their size, and leave the gap a² - ab - b²
for (const [a, b] of [[5, 3], [8, 5], [4.6, 3.4], [5.4, 2.6]]) {
  const p = X.puzzle(a, b), W = 2 * a + b, to = p.map((x) => X.moved(x));
  near(p.reduce((s, x) => s + X.area(x.at), 0), (a + b) ** 2);
  p.forEach((x, i) => near(X.area(x.at), X.area(to[i])));
  for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) near(X.area(X.meet(p[i].at, p[j].at)) || 0, 0);
  assert(has([[0, 0], [a + b, 0], [a + b, b]], to[0]) && has([[W, a], [a, a], [a, a - b]], to[1]));
  assert(has([[a + b, 0], [W, 0], [W, a], [a + b, b]], to[2]) && has([[a, a], [0, a], [0, 0], [a, a - b]], to[3]));
  near(X.area(X.gap(a, b)), a * a - a * b - b * b);
  near(a * W - (a + b) ** 2, a * a - a * b - b * b);
}
{
  const g = (1 + Math.sqrt(5)) / 2;
  near(g * g - g - 1, 0);
  for (let a = 1; a < 200; a++) for (let b = 1; b <= a; b++) assert(a * a - a * b - b * b !== 0);
  for (let a = 1, b = 1; a < 5000; [a, b] = [a + b, a]) assert.equal(Math.abs(a * a - a * b - b * b), 1);
}

// two pavings with the same shifts: the pieces of the one tile fill the other
for (const k of [0, 0.7, 2, 3, 5.3, 8]) {
  const all = X.recut(3, 2, k), Q = X.lean(3, 2, k), back = all.map((p) => X.shift(p.at, p.back));
  near(all.reduce((s, p) => s + X.area(p.at), 0), 6);
  for (const p of back) near(X.area(X.meet(p, Q)), X.area(p));
  for (let i = 0; i < back.length; i++) for (let j = 0; j < i; j++) near(X.area(X.meet(back[i], back[j])) || 0, 0);
}

// counting dots, turned or not
for (const f of Object.values(X.figures)) for (const w of [0, 0.4, 1.1]) near(X.dots(f, 300, w) / 300 ** 2, f.size, 0.02);

// one tile: more than a tile's worth of cells must overlap
for (let t = 0; t < 200; t++) {
  const q = 6, s = new Uint8Array(12 * q * q), n = 1 + Math.floor(Math.random() * 60);
  for (let i = 0; i < n; i++) s[Math.floor(Math.random() * s.length)] = 1;
  if (s.reduce((a, b) => a + b) > q * q) assert(X.pile(s, 4, 3, q).some((v) => v > 1));
}

// primes as sums of two squares, by a marked point in the disc with r² = 3p/2
for (let p = 5; p < 2000; p += 4) {
  if ([...Array(Math.floor(Math.sqrt(p)) - 1)].some((_, i) => p % (i + 2) === 0)) continue;
  let u = 1;
  while ((u * u + 1) % p) u++;
  let found = 0;
  const r = Math.floor(Math.sqrt(1.5 * p));
  for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++) if ((x || y) && x * x + y * y <= 1.5 * p && (y - u * x) % p === 0) assert.equal(x * x + y * y, p), found++;
  assert(found > 0);
}

// halving: in each half that is chosen, less than its length was paid, and the point found is not covered
for (let t = 0; t < 300; t++) {
  const money = 0.05 + 0.9 * Math.random(), cover = X.fractions(60).map(([p, q], k) => [p / q - money / 2 ** (k + 2), p / q + money / 2 ** (k + 2)]);
  if (t % 2) cover.push([Math.random() / 2, 0.5 + (0.99 - money) / 9]);
  if (cover.reduce((s, [a, b]) => s + b - a, 0) >= 1) continue;
  let win = [0, 1];
  for (let i = 0; i < 45 && X.paid(cover, ...win) > 0; i++) (win = X.half(cover, win)), assert(X.paid(cover, ...win) < win[1] - win[0]);
  const x = (win[0] + win[1]) / 2;
  assert(!cover.some(([a, b]) => a < x && x < b));
}

// the dust
{
  let cut = 0;
  for (let n = 1; n < 40; n++) (cut += 2 ** (n - 1) / 4 ** n), assert((1 - cut) / 2 ** n < 1 / 2 ** n);
  near(cut, 0.5);
}

// coins
for (const p of ["1", "1011", "000", "10"]) for (const n of [3, 8, 11]) near(X.chance(n, p), X.contains(n, p).filter(Boolean).length / 2 ** n);
for (let m = 1; m < 60; m++) assert(1 - X.chance(4 * m, "1011") <= (15 / 16) ** m + 1e-12);
for (let i = 0; i < 2 ** 10; i++) assert(![...i.toString(2).padStart(10, "0")].map((c) => c + c).join("").includes("1011"));

// room on the circle
for (let n = 2; n < 17; n++) assert(2 ** n < (n + 1) ** 4);
assert.equal(2 ** 17, 131072);
assert.equal(18 ** 4, 104976);

// words: their number, their motions, remainders of 5
const all = X.words(6), key = (p) => p.map((v) => (v + 0).toFixed(7)).join();
for (let n = 1; n < 7; n++) assert.equal(all.filter((w) => w.length === n).length, 4 * 3 ** (n - 1));
assert.equal(new Set(all.map((w) => key(X.move(w, X.start)))).size, all.length);
for (let n = 0; n < 7; n++) assert.equal(new Set(all.filter((w) => w.length <= n).map((w) => X.around(w).toFixed(9))).size, 2 * n * n + 2 * n + 1);
const five = { a: ([x, y, z]) => [3 * x - 4 * y, 4 * x + 3 * y, 5 * z], A: ([x, y, z]) => [3 * x + 4 * y, -4 * x + 3 * y, 5 * z], b: ([x, y, z]) => [5 * x, 3 * y - 4 * z, 4 * y + 3 * z], B: ([x, y, z]) => [5 * x, 3 * y + 4 * z, -4 * y + 3 * z] };
const mod = (p) => p.map((v) => ((v % 5) + 5) % 5);
const vec = { a: [1, 3, 0], A: [3, 1, 0], b: [0, 1, 3], B: [0, 3, 1] }, fac = { a: ([x, y]) => 3 * x + y, A: ([x, y]) => x + 3 * y, b: ([, y, z]) => 3 * y + z, B: ([, y, z]) => y + 3 * z };
for (let x = 0; x < 5; x++) for (let y = 0; y < 5; y++) for (let z = 0; z < 5; z++) for (const c in five) assert.deepEqual(mod(five[c]([x, y, z])), mod(vec[c].map((v) => v * fac[c]([x, y, z]))));
for (const c in vec) for (const d in fac) assert.equal(fac[d](vec[c]) % 5 === 0, d === X.back[c]);
for (const w of all) if (w) assert(mod([...w].reduceRight((p, c) => five[c](p), "aA".includes(w[w.length - 1]) ? [1, 0, 0] : [0, 0, 1])).some(Boolean));
for (const m of ["a", "b"]) {
  const small = X.words(5), got = [...all.filter((w) => w[0] === m), ...all.filter((w) => w[0] === X.back[m]).map((w) => X.before(m, w))];
  assert.equal(new Set(got).size, got.length);
  assert(small.every((w) => got.includes(w)));
  const p = [0.2, 0.5, 0.7];
  X.part(m, 1, p).forEach((v, i) => near(v, X.move(m, p)[i]));
}

// a whole side: black minus white of a rectangle that begins at a corner of the board
{
  const h = (t) => ((s) => (s <= 0.5 ? s : 1 - s))(t - Math.floor(t));
  const tone = (x, y) => ((Math.floor(2 * x) + Math.floor(2 * y)) % 2 ? -1 : 1);
  for (const [a, b] of [[1.3, 0.7], [2.5, 1.9], [2, 1.7], [3.2, 1]]) {
    let s = 0;
    const N = 400;
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) s += tone(((i + 0.5) * a) / N, ((j + 0.5) * b) / N);
    near(Math.abs((s * a * b) / N / N), h(a) * h(b), 0.02);
  }
}
// close to a fraction
for (const x of [Math.SQRT2, Math.PI, Math.E]) for (let N = 1; N < 400; N++) assert(Array.from({ length: N }, (_, i) => i + 1).some((q) => Math.abs(q * x - Math.round(q * x)) < 1 / N));
for (let q = 1; q < 1000; q++) assert((2 * (q + 1)) / q ** 3 <= 4 / q ** 2 + 1e-15);
near(Math.PI / (8 * Math.sqrt(3)), 0.2267, 1e-4);
near((Math.acos(0.6) * 180) / Math.PI, 53.13, 0.01);
