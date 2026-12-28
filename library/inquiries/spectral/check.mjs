// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, dot, apply, numbers, net } = X;
const close = (a, b, e = 1e-7) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const list = (a, b, e) => (assert.equal(a.length, b.length), a.forEach((x, i) => close(x, b[i], e)));
let seed = 3;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const table = (n, f = () => 4 * rnd() - 2) => { const A = range(n).map(() => Array(n).fill(0)); for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) A[i][j] = A[j][i] = f(i, j); return A; };
const times = (A, B) => A.map((r) => range(B[0].length).map((j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
const down = (l) => [...l].sort((a, b) => b - a), part = (A, on) => on.map((i) => on.map((j) => A[i][j]));
const phi = (1 + Math.sqrt(5)) / 2;

// the cloud
for (const P of Object.values(X.clouds)) {
  const C = X.centred(P), a = X.longest(C), all = C.reduce((s, p) => s + dot(p, p), 0);
  for (const t of range(180)) {
    assert(X.spread(C, a) >= X.spread(C, (t * Math.PI) / 180) - 1e-6 && X.spread(C, a + Math.PI / 2) <= X.spread(C, (t * Math.PI) / 180) + 1e-6);
    close(X.spread(C, t) + X.spread(C, t + Math.PI / 2), all, 1e-6);
  }
}
// turning away: falls by 2b², keeps the diagonal sum and the sum of squares
for (let k = 0; k < 200; k++) {
  const n = 2 + int(5), A = table(n), p = int(n - 1), q = p + 1 + int(n - 1 - p), B = X.turnAway(A, p, q), sq = (T) => T.flat().reduce((s, x) => s + x * x, 0);
  close(X.beside(A) - X.beside(B), 2 * A[p][q] ** 2);
  close(sq(A), sq(B));
  close(A.reduce((s, r, i) => s + r[i], 0), B.reduce((s, r, i) => s + r[i], 0));
}
{
  let A = X.tables.first;
  const S = X.beside(A);
  for (const _ of range(12)) A = X.turnAway(A, ...X.largest(A));
  assert(X.beside(A) < 1e-3 * S, `${X.beside(A)} of ${S}`);
}
// the thrown book
{
  assert(X.J[0] < X.J[1] && X.J[1] < X.J[2]);
  const start = (i, e) => { const L = [e, e, e]; L[i] = 1; const l = Math.hypot(...L); return L.map((x) => x / l); };
  const far = (i, e) => { const s = start(i, e); return Math.max(...X.way(s).map((L) => X.angle(s, L))); };
  for (const i of [0, 2]) assert(far(i, 0.04) < 20, `${far(i, 0.04)}`);
  assert(far(1, 0.04) > 170, `${far(1, 0.04)}`);
  for (const L of X.way(start(1, 0.1))) close(X.energy(L), X.energy(start(1, 0.1)), 1e-6);
}
// nets
{
  list(numbers(X.pathTable(4)), [phi, 1 / phi, -1 / phi, -phi]);
  for (let k = 0; k < 30; k++) {
    const n = 3 + int(4), A = table(n, (i, j) => (i === j ? 0 : +(rnd() < 0.5))), l = numbers(A), lines = A.flat().reduce((s, x) => s + x, 0) / 2;
    close(l.reduce((s, x) => s + x * x, 0), 2 * lines);
    const A3 = times(times(A, A), A);
    close(l.reduce((s, x) => s + x ** 3, 0), A3.reduce((s, r, i) => s + r[i], 0), 1e-6);
  }
  const star = net(5, range(4).map((k) => [0, k + 1])), square = net(5, [[0, 1], [1, 2], [2, 3], [3, 0]]);
  list(numbers(star), [2, 0, 0, 0, -2]);
  list(numbers(square), [2, 0, 0, 0, -2]);
}
// friendship: all nets with 3 to 6 people
for (const n of [3, 4, 5, 6]) {
  const pairs = range(n).flatMap((a) => range(a).map((b) => [b, a])), good = [];
  for (let s = 0; s < 2 ** pairs.length; s++) { const A = net(n, pairs.filter((_, i) => (s >> i) & 1)); if (pairs.every(([a, b]) => X.common(A, a, b) === 1)) good.push(A); }
  assert.equal(good.length > 0, n % 2 === 1);
  assert(good.every((A) => A.some((r) => r.reduce((x, y) => x + y) === n - 1)));
}
for (const n of [3, 5, 7]) { const A = net(n, X.windmill(n)); for (const a of range(n)) for (const b of range(a)) assert.equal(X.common(A, a, b), 1); }
// interlacing and calm
for (let k = 0; k < 150; k++) {
  const n = 3 + int(5), A = table(n), on = range(n).filter(() => rnd() < 0.7), l = numbers(A);
  if (on.length) numbers(part(A, on)).forEach((m, i) => assert(l[i] >= m - 1e-7 && m >= l[i + n - on.length] - 1e-7));
  const E = table(n, () => 0.1 * rnd()), size = Math.max(...numbers(E).map(Math.abs));
  numbers(A.map((r, i) => r.map((x, j) => x + E[i][j]))).forEach((m, i) => assert(Math.abs(m - l[i]) <= size + 1e-7));
}
// the cube
for (const n of [1, 2, 3, 4, 5]) {
  const A = X.signed(n), N = 2 ** n;
  times(A, A).forEach((r, i) => r.forEach((x, j) => assert.equal(x, i === j ? n : 0)));
  X.cube(n).forEach((l, a) => assert.deepEqual(range(N).filter((b) => A[a][b]), [...l].sort((x, y) => x - y)));
}
for (const n of [3, 4]) {
  // the least largest number for one corner more than half
  const N = 2 ** n, need = N / 2 + 1;
  let best = n;
  for (let s = 0; s < 2 ** N; s++) {
    let c = 0;
    for (let t = s; t; t &= t - 1) c++;
    if (c === need) best = Math.min(best, Math.max(...X.near(n, range(N).map((a) => (s >> a) & 1))));
  }
  assert.equal(best, 2);
}
// a net draws itself
for (const [k, G] of Object.entries(X.nets)) {
  const L = X.laplace(G), l = numbers(L).reverse();
  close(l[0], 0);
  assert(l[1] > 1e-6, k);
  let d = X.scatter(G.n);
  const first = X.lengths(L, d);
  for (const _ of range(3000)) d = X.step(L, d);
  close(X.lengths(L, d), l[1] + l[2], 1e-4);
  assert(first > 2 * (l[1] + l[2]), k);
  for (let t = 0; t < 40; t++) assert(X.lengths(L, X.scatter(G.n, 100 + t)) >= l[1] + l[2] - 1e-9);
}
{
  const G = X.nets.halves, l = numbers(X.laplace(G)).reverse();
  assert.equal(G.lines.filter(([a, b]) => a < 10 !== b < 10).length, 2);
  assert(l[1] <= (2 * 20) / 100 + 1e-9);
}
// the touch
{
  close(Math.hypot(...X.roots(1e-8)[3]), 0.1);
  const l = numbers(X.pathTable(8)), m = numbers(X.pathTable(8, 1e-3));
  l.forEach((x, i) => assert(Math.abs(x - m[i]) <= 1e-3 + 1e-9));
}
// the problems
{
  for (const d of range(200).slice(2)) {
    const r = Math.sqrt(4 * d - 3), whole = Number.isInteger(r), ok = whole ? Number.isInteger((d * d - 2 * d) / r) && ((d * d - 2 * d) / r + d * d) % 2 === 0 : d === 2;
    assert.equal(ok, [2, 3, 7, 57].includes(d), `${d}`);
  }
  assert.equal(57 ** 2 + 1, 3250);
  const petersen = net(10, range(5).flatMap((k) => [[k, (k + 1) % 5], [k, 5 + k], [5 + k, 5 + ((k + 2) % 5)]])), five = net(5, range(5).map((k) => [k, (k + 1) % 5]));
  list(numbers(petersen), [3, 1, 1, 1, 1, 1, -2, -2, -2, -2]);
  close(numbers(five)[4], -phi);
  const free = (A) => Math.max(...range(2 ** A.length).map((s) => { const g = range(A.length).filter((i) => (s >> i) & 1); return g.every((i) => g.every((j) => !A[i][j])) ? g.length : 0; }));
  assert.deepEqual([free(petersen), free(five)], [4, 2]);
  for (const a of range(10)) for (const b of range(a)) assert.equal(X.common(petersen, a, b), petersen[a][b] ? 0 : 1);
  const chain = (n) => X.pathTable(n).map((r, i) => r.map((x, j) => (i === j ? 2 : -x))), old = numbers(chain(7)), held = numbers(part(chain(7), [0, 1, 2, 4, 5, 6]));
  list(numbers(chain(3)), [2 + Math.SQRT2, 2, 2 - Math.SQRT2]);
  list(held, [2 + Math.SQRT2, 2 + Math.SQRT2, 2, 2, 2 - Math.SQRT2, 2 - Math.SQRT2]);
  assert.equal(old.filter((x) => held.some((y) => Math.abs(x - y) < 1e-6)).length, 3);
  list(down(old), old);
}
console.log("spectral: all right");
