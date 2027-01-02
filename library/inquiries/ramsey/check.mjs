// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
const choose = (n, k) => range(k).reduce((c, i) => (c * BigInt(n - i)) / BigInt(i + 1), 1n);

// Sim: six points never end in a draw, always with two triangles; five do, and only as two rings
for (const n of [5, 6]) {
  const all = X.pairs(n), at = Object.fromEntries(all.map(([i, j], k) => [`${i}-${j}`, k]));
  let least = 99, draws = 0;
  for (let m = 0; m < 1 << all.length; m++) {
    const of = (i, j) => 1 + ((m >> at[`${i}-${j}`]) & 1), k = X.oneColoured(n, of).length;
    least = Math.min(least, k);
    if (m % 97 === 0 || n === 5) assert.equal(X.mixed(n, of), 2 * (Number(choose(n, 3)) - k));
    if (!k) {
      draws++;
      for (const v of range(n)) assert.equal(range(n).filter((u) => u !== v && of(Math.min(u, v), Math.max(u, v)) === 1).length, 2);
    }
  }
  assert.equal(least, n === 5 ? 0 : 2);
  assert.equal(draws, n === 5 ? 12 : 0);
}

// circles
const sizes = (n, near) => X.circle(n, near).map((g) => g.length);
assert.deepEqual(sizes(5, [1]), [2, 2]);
assert.deepEqual(sizes(8, [1, 4]), [2, 3]);
assert.deepEqual(sizes(17, [1, 2, 4, 8]), [3, 3]);
for (let m = 0; m < 512; m++) assert(Math.max(...sizes(18, range(9, 1).filter((d) => (m >> (d - 1)) & 1))) >= 4);
{
  const sq = new Set(range(16, 1).map((x) => (x * x) % 17));
  assert.deepEqual([...sq].sort((a, b) => a - b), [1, 2, 4, 8, 9, 13, 15, 16]);
  assert.deepEqual([...sq].filter((x) => sq.has(x - 1)).sort((a, b) => a - b), [2, 9, 16]);
  assert([7, 14].every((x) => !sq.has(x)));
  assert([...sq].every((x) => !sq.has((3 * x) % 17)));
}
assert.equal(choose(18, 9), 48620n);
assert.equal(choose(20, 10), 184756n);
assert.equal(choose(22, 11), 705432n);
assert(2n ** 20n > 1000000n && 2n ** 903n > 10n ** 271n && choose(43, 2) === 903n);

// the crowd: whatever one takes, if one keeps the larger part, eight are chosen and five of them are of a kind
for (const f of Object.values(X.rules))
  for (let t = 0; t < 300; t++) {
    let rest = range(255, 1);
    const row = [];
    while (rest.length) {
      const v = rest[Math.floor(Math.random() * rest.length)], a = rest.filter((u) => u !== v && f(u, v)), b = rest.filter((u) => u !== v && !f(u, v));
      assert.equal(a.length, rest.filter((u) => u !== v && f(v, u)).length);
      row.push([v, a.length >= b.length]);
      rest = a.length >= b.length ? a : b;
    }
    assert(row.length >= 8);
    for (const c of [true, false]) {
      const g = [...row.slice(0, -1).filter(([, k]) => k === c), row[row.length - 1]].map(([v]) => v);
      assert(g.every((u, i) => g.every((v, j) => j <= i || f(u, v) === c)));
    }
    const reds = row.slice(0, -1).filter(([, k]) => k).length;
    assert(Math.max(reds, row.length - 1 - reds) + 1 >= 5);
  }

// convex polygons: against a direct test, and the eight points
{
  const inside = (p, t) => new Set([0, 1, 2].map((i) => Math.sign(X.turn(t[i], t[(i + 1) % 3], p)))).size === 1;
  const isConvex = (g) => g.every((p) => !X.triples(g.length).some((t) => !t.some((i) => g[i] === p) && inside(p, t.map((i) => g[i]))));
  const direct = (pts) => Math.max(...range(1 << pts.length).map((m) => pts.filter((_, i) => (m >> i) & 1)).filter((g) => g.length > 2 && isConvex(g)).map((g) => g.length));
  const eight = [[1, 0], [0, 1], [-1, 0], [0, -1], [3, -1], [1, 3], [-3, 1], [-1, -3]];
  assert(!X.inLine(eight));
  assert.equal(direct(eight), 4);
  assert.equal(X.convex(eight).length, 4);
  let nine = 0, five = 0;
  for (let k = 0; k < 400; k++) {
    const n = k % 2 ? 7 : 5, pts = range(n).map(() => [Math.floor(Math.random() * 25), Math.floor(Math.random() * 17)]);
    if (X.inLine(pts)) continue;
    const c = X.convex(pts);
    assert.equal(c.length, direct(pts));
    assert(isConvex(c.map((i) => pts[i])));
    if (n === 5) five++, assert(c.length >= 4);
    // all groups of three turn the same way: convex
    const s = [...pts].sort((a, b) => a[0] - b[0]);
    if (new Set(s.map((p) => p[0])).size === n && new Set(X.triples(n).map((t) => Math.sign(X.turn(...t.map((i) => s[i]))))).size === 1) assert.equal(c.length, n);
  }
  for (let k = 0; k < 400; k++) {
    const pts = range(9).map(() => [Math.floor(Math.random() * 60), Math.floor(Math.random() * 60)]);
    if (!X.inLine(pts)) nine++, assert(X.convex(pts).length >= 5);
  }
  assert(nine > 50 && five > 50);
}

// lists without sums
const far = (c) => {
  let best = 0;
  const go = (n, lists) => {
    best = Math.max(best, n - 1);
    lists.some((l, i) => (X.sum(l, n) || go(n + 1, lists.with(i, [...l, n])), !l.length));
  };
  go(1, Array(c).fill([]));
  return best;
};
assert.equal(far(2), 4);
assert.equal(far(3), 13);

// Fermat's equation among remainders
const T = (c) => (c === 1 ? 3 : c * (T(c - 1) - 1) + 2);
assert.deepEqual([2, 3, 4].map(T), [6, 17, 66]);
const prime = (n) => n > 1 && range(Math.max(0, Math.floor(Math.sqrt(n)) - 1), 2).every((d) => n % d);
const solves = (n, p) => {
  const pow = new Set(range(p - 1, 1).map((x) => range(n).reduce((a) => (a * x) % p, 1)));
  return [...pow].some((a) => [...pow].some((b) => pow.has((a + b) % p)));
};
assert.deepEqual(range(400, 2).filter((p) => prime(p) && !solves(3, p)), [2, 7, 13]);
for (let p = 67; p < 500; p++) if (prime(p)) assert(solves(4, p) && solves(2, p));
assert(!solves(2, 5));

// rows
const row3 = (c) => c.some((_, a) => range(c.length, 1).some((d) => a + 2 * d < c.length && c[a] === c[a + d] && c[a] === c[a + 2 * d]));
assert(!row3([1, 1, 2, 2, 1, 1, 2, 2]));
for (let m = 0; m < 512; m++) assert(row3(range(9).map((i) => (m >> i) & 1)));
{
  let best = 0;
  const c = [];
  const go = () => {
    best = Math.max(best, c.length);
    for (let k = 0; k < 3; k++) {
      const n = c.length;
      if (range(Math.floor(n / 2), 1).some((d) => c[n - d] === k && c[n - 2 * d] === k)) continue;
      c.push(k);
      go();
      c.pop();
    }
  };
  go();
  assert.equal(best, 26);
}
assert.equal(7 * (2 * 3 ** 7 + 1), 30625);
assert(30625 * Math.log10(3) > 14000);
for (let m = 0; m < 32; m++)
  for (const g of [1, 11, 32]) {
    const p = range(5).map((i) => 1 + ((m >> i) & 1)), { u, v, w, done } = X.aim(p);
    assert(u < v && v < 3 && w < 5 && p[u] === p[v] && w - v === v - u);
    if (done) continue;
    assert.notEqual(p[w], p[u]);
    assert.equal(5 * g + v - u, 10 * g + w - (5 * g + v));
  }

// boards: the numbers of lines, no draw in the cube, and a draw if only lines of words count
for (const n of [1, 2, 3, 4]) {
  assert.equal(X.lines(n, false).length, 4 ** n - 3 ** n);
  assert.equal(X.lines(n, true).length, (5 ** n - 3 ** n) / 2);
}
const draw = (n, bent) => {
  const by = range(3 ** n).map(() => []), c = [];
  for (const l of X.lines(n, bent)) {
    const s = [...l].sort((a, b) => a - b);
    by[s[2]].push(s);
  }
  const go = (i) => i === 3 ** n || [1, 2].some((v) => ((c[i] = v), by[i].every(([a, b]) => c[a] !== v || c[b] !== v) && go(i + 1)));
  return go(0);
};
assert(draw(2, true) && !draw(3, true) && draw(3, false) && !draw(4, false));

// equations: a base that avoids a solution, where no choice of coefficients has the sum 0
for (const a of range(6, 1))
  for (const b of range(7))
    for (const c of range(6, 1)) {
      const eq = [a, b, c], p = [2, 3, 5, 7, 11, 13, 17, 19].find((q) => q > a + b + c);
      if (!X.free(eq)) assert.equal(X.solution(eq, (x) => X.digit(x, p), 90), null);
      else for (const q of [2, 3, 5, 7]) assert(X.solution(eq, (x) => X.digit(x, q), 1500));
    }
assert.equal(X.solution([1, 1, 3], (x) => X.digit(x, 5), 300), null);

// up or down: a hundred without eleven
{
  const h = range(10).flatMap((g) => range(10).map((i) => 10 * (9 - g) + i));
  for (const up of [true, false]) {
    const best = [];
    h.forEach((x, i) => (best[i] = 1 + Math.max(0, ...range(i).filter((j) => h[j] < x === up).map((j) => best[j]))));
    assert.equal(Math.max(...best), 10);
  }
}
