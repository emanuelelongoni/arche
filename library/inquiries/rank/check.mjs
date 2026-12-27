// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
/** Rank of a table of whole numbers modulo a prime. */
const rankMod = (rows, p) => {
  const R = rows.map((r) => r.map((x) => ((x % p) + p) % p)), inv = (a) => { let r = 1; for (let e = p - 2, b = a; e > 0; e >>= 1, b = (b * b) % p) if (e & 1) r = (r * b) % p; return r; };
  let r = 0;
  for (let c = 0; c < (R[0]?.length ?? 0) && r < R.length; c++) {
    const k = R.findIndex((row, i) => i >= r && row[c]);
    if (k < 0) continue;
    [R[r], R[k]] = [R[k], R[r]];
    const d = inv(R[r][c]);
    for (let i = r + 1; i < R.length; i++) if (R[i][c]) { const f = (R[i][c] * d) % p; for (let j = c; j < R[i].length; j++) R[i][j] = (R[i][j] + (p - f) * R[r][j]) % p; }
    r++;
  }
  return r;
};
const big = 32749;

// the coffee: known means calculable; eight places at least, and fewer never do
{
  const all = range(20).map((k) => `${Math.floor(k / 5)} ${k % 5}`), knows = (s) => range(4).every((i) => range(5).every((j) => X.known(s, i, j)));
  for (let k = 0; k < 4000; k++) {
    const s = all.filter(() => rnd() < 0.42);
    if (knows(s)) assert(s.length >= 8);
    // the table can be changed without changing the places seen, exactly if something is not known
    const at = X.islands(s), pieces = new Set(at).size;
    assert.equal(pieces === 1, knows(s));
  }
  assert(knows(["0 0", "0 1", "0 2", "0 3", "0 4", "1 0", "2 0", "3 0"]));
}

// strip: the count does not depend on what is pressed
{
  const want = { sum: 2, squares: 3, board: 2, any: 4 };
  for (const [k, { rows }] of Object.entries(X.tables))
    for (let run = 0; run < 200; run++) {
      let t = rows, n = 0;
      while (!X.empty(t)) {
        const on = t.flatMap((r, i) => r.map((x, j) => (x[0] ? [i, j] : null))).filter(Boolean), [p, q] = on[int(on.length)];
        t = X.strip(t, p, q);
        assert(t[p].every(([a]) => a === 0) && t.every((r) => r[q][0] === 0));
        n++;
      }
      assert.equal(n, want[k], k);
    }
  const N = range(40, 1);
  assert.equal(rankMod(N.map((i) => N.map((j) => (i + j) ** 2)), big), 3);
  assert.equal(rankMod([[1, 2, 3], [2, 3, 5], [3, 5, 8]], big), 2);
  for (let x = 0; x < 30; x++) assert.equal(rankMod([[1, 2, 3], [2, 4, 6], [1, 1, x]], big), 2), x !== 8 && assert.equal(rankMod([[1, 2, 3], [2, 3, 5], [3, 5, x]], big), 3);
  for (const i of N) for (const j of N) close(Math.cos(i - j), Math.cos(i) * Math.cos(j) + Math.sin(i) * Math.sin(j));
}

// clubs: with 4 people the most odd clubs are 4, the most even ones 4 (with the empty one); with 5 people 5 and 4
for (const n of [3, 4, 5]) {
  const sets = range(1 << n).map((s) => range(n).map((i) => (s >> i) & 1));
  const most = (own) => {
    const L = sets.filter((s) => X.shared(s, s) % 2 === own);
    let best = 0;
    const go = (from, have) => {
      best = Math.max(best, have.length);
      for (let i = from; i < L.length; i++) if (have.every((h) => X.shared(h, L[i]) % 2 === 0)) go(i + 1, [...have, L[i]]);
    };
    go(0, []);
    return best;
  };
  assert.equal(most(1), n);
  assert.equal(most(0), 2 ** Math.floor(n / 2));
}
{
  const leave = range(4).map((k) => [...range(4).map((i) => +(i !== k)), 0, 0]), six = [...leave, [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]];
  assert.equal(X.broken(six), null);
  assert.equal(2 ** 5, 32);
  let c = 1;
  for (let k = 0; k < 7; k++) c = (c * (32 - k)) / (k + 1);
  assert(c > 3e6 && c < 4e6);
  assert.deepEqual(X.broken([[1, 1, 0, 0, 0, 0]]), { size: 0 });
  assert.deepEqual(X.broken([[1, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0]]), { pair: [0, 1] });
}
// exactly k in common: exhaustive for five people
for (const k of [1, 2, 3]) {
  const n = 5, L = range(1 << n).map((s) => range(n).map((i) => (s >> i) & 1));
  let best = 0;
  const go = (from, have) => { best = Math.max(best, have.length); for (let i = from; i < L.length; i++) if (have.every((h) => X.shared(h, L[i]) === k)) go(i + 1, [...have, L[i]]); };
  go(0, []);
  assert(best <= n);
}
// points and lines: random choices of lattice points
for (let run = 0; run < 400; run++) {
  const P = [...new Set(range(4 + int(8)).map(() => `${int(4)} ${int(4)}`))].map((s) => s.split(" ").map(Number)), lines = new Set();
  P.forEach(([a, b], i) => P.slice(0, i).forEach(([c, d]) => lines.add(P.map(([x, y], k) => ((c - a) * (y - b) === (d - b) * (x - a) ? k : "")).join())));
  if (P.length > 1 && lines.size > 1) assert(lines.size >= P.length);
}

// lamps
const silentOf = {};
for (const n of [3, 4, 5, 6]) {
  const N = n * n, all = Array(N).fill(1), { x, silent } = X.solve(n, all);
  silentOf[n] = silent.length;
  assert(x && X.light(n, x).every(Boolean), "all lamps can be lit");
  for (const s of silent) assert(X.light(n, s).every((v) => !v) && X.shared(s, s) % 2 === 0);
  for (let run = 0; run < 300; run++) {
    const b = range(N).map(() => int(2)), s = X.solve(n, b), even = silent.every((y) => X.shared(y, b) % 2 === 0);
    assert.equal(!!s.x, even);
    if (s.x) assert.deepEqual(X.light(n, s.x), b);
  }
}
assert.equal(silentOf[5], 2);
assert.equal(silentOf[3], 0);
// any symmetrical house
for (let run = 0; run < 300; run++) {
  const N = 2 + int(7), A = range(N).map(() => Array(N).fill(0));
  range(N).forEach((i) => { A[i][i] = 1; range(i).forEach((j) => (A[i][j] = A[j][i] = int(2))); });
  let ok = false;
  for (let s = 0; s < 1 << N && !ok; s++) ok = range(N).every((i) => range(N).reduce((t, j) => t + A[i][j] * ((s >> j) & 1), 0) % 2 === 1);
  assert(ok);
}

// the picture
{
  const A = X.scene(), P = X.parts(A), n = X.SIDE, dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  assert.equal(P.length, 48);
  for (let i = 0; i < 48; i++) for (let j = 0; j <= i; j++) close(dot(P[i].right, P[j].right), +(i === j), 1e-8), i !== j && assert(Math.abs(dot(P[i].left, P[j].left)) < 1e-7);
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) close(P.reduce((s, p) => s + p.left[i] * p.right[j], 0), A[i][j], 1e-8);
  console.log("  sizes of the picture:", P.slice(0, 14).map((p) => p.size.toFixed(2)).join(" "), "...", P[47].size.toExponential(1));
}

// conversations: the fewest bits, and the bound by the rank
{
  const n = {};
  for (const [k, { size, f }] of Object.entries(X.questions)) {
    const all = range(size), r = rankMod(all.map((x) => all.map((y) => f(x, y))), big);
    n[k] = X.fewest(f, all, all);
    assert(2 ** n[k] >= r, k);
  }
  assert.deepEqual(n, { equal: 3, even: 2, less: 3, common: 3 });
}
assert(4 * Math.log(1e6) * 100 < 5527 && 4 * Math.log(1e6) * 100 > 5526);
for (let t = 0; t < 5; t += 0.01) assert(Math.cosh(t) <= Math.exp((t * t) / 2) + 1e-12);
{
  // nearly the diagonal, for a small case that a computer can hold
  const N = 60, e = 0.5, d = Math.floor((4 * Math.log(N)) / e ** 2) + 1;
  let ok = false;
  for (let run = 0; run < 60 && !ok; run++) {
    const S = range(N).map(() => range(d).map(() => (rnd() < 0.5 ? 1 : -1)));
    ok = S.every((a, i) => S.slice(0, i).every((b) => Math.abs(X.shared(a, b)) / d <= e));
  }
  assert(ok);
}

// multiplications
{
  const lines3 = [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 1, 1]];
  for (const w of Object.values(X.wanted)) for (const r of w.results) assert(X.mix(lines3.map(X.product), r));
  // with multiples from -3 to 3 two lines never do, for either rule
  const L = [];
  for (let p = -3; p <= 3; p++) for (let q = -3; q <= 3; q++) if (p || q) L.push([p, q]);
  const P = L.flatMap((a) => L.map((b) => X.product([...a, ...b])));
  for (const w of Object.values(X.wanted)) {
    // a line that takes part in two lines for both results is itself a mixture of the results
    const inside = P.filter((x) => X.mix(w.results, x));
    assert(inside.every((x) => rankMod([x, w.results[0]], big) === 1 && w === X.wanted.small) || inside.length === 0);
  }
  const [r] = X.mix([[2, 0, 0, 0]], [1, 0, 0, 0]);
  assert.deepEqual(r, [1, 2]);
}
{
  // Strassen
  const [a, b, c, d, e, f, g, h] = range(8).map(() => int(50) - 25);
  const p1 = a * (f - h), p2 = (a + b) * h, p3 = (c + d) * e, p4 = d * (g - e), p5 = (a + d) * (e + h), p6 = (b - d) * (g + h), p7 = (a - c) * (e + f);
  assert.deepEqual([p5 + p4 - p2 + p6, p1 + p2, p3 + p4, p5 + p1 - p3 - p7], [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h]);
  assert.equal(7 ** 10, 282475249);
  assert.equal(8 ** 10, 1073741824);
}

// the problems
{
  const stones = range(13).map((i) => range(13).map((j) => +(i !== j)));
  assert.equal(rankMod(stones.slice(0, 12).map((r) => r.slice(0, 12)), 2), 12);
  for (let run = 0; run < 200; run++) {
    // any way to lay six against six has rank 12
    const T = range(13).map((i) => { const o = range(13).filter((j) => j !== i).sort(() => rnd() - 0.5), r = Array(13).fill(0); o.forEach((j, k) => (r[j] = k < 6 ? 1 : -1)); return r; });
    assert.equal(rankMod(T, big), 12);
  }
  const g = (a, b) => (b ? g(b, a % b) : a), N = range(30, 1);
  assert.equal(rankMod(N.map((i) => N.map((j) => g(i, j))), big), 30);
  const fib = [0, 1];
  for (let i = 2; i < 20; i++) fib.push(fib[i - 1] + fib[i - 2]);
  assert.equal(rankMod(range(9).map((i) => range(9).map((j) => fib[i + j])), big), 2);
}
// everybody once: with four and five people fewer than n - 1 evenings do not do
for (const n of [4, 5]) {
  const pairs = [], name = (i, j) => pairs.findIndex(([a, b]) => a === Math.min(i, j) && b === Math.max(i, j));
  range(n).forEach((i) => range(i).forEach((j) => pairs.push([j, i])));
  const evenings = new Set();
  for (let k = 0; k < 3 ** n; k++) {
    const s = range(n).map((i) => Math.floor(k / 3 ** i) % 3);
    let m = 0;
    range(n).forEach((i) => range(n).forEach((j) => s[i] === 1 && s[j] === 2 && (m |= 1 << name(i, j))));
    if (m) evenings.add(m);
  }
  const E = [...evenings], full = (1 << pairs.length) - 1;
  const can = (left, k) => left === 0 || (k > 0 && E.some((m) => (m & left) === m && m & (left & -left) && can(left ^ m, k - 1)));
  assert(!can(full, n - 2) && can(full, n - 1));
}
