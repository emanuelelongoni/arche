// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
const put = (s, w, v) => s.map((x, i) => (i === w ? v : x)), free = (s) => range(10).filter((w) => !s[w]);
/** Rank by elimination, modulo p or with real numbers. */
const rank = (rows, p = 0) => {
  const R = rows.map((r) => [...r]);
  let r = 0;
  for (let c = 0; c < (R[0]?.length ?? 0) && r < R.length; c++) {
    let k = r;
    for (let i = r; i < R.length; i++) if (Math.abs(R[i][c]) > Math.abs(R[k][c])) k = i;
    if (p ? !R[k][c] : Math.abs(R[k][c]) < 1e-8) continue;
    [R[r], R[k]] = [R[k], R[r]];
    for (let i = r + 1; i < R.length; i++) {
      const f = p ? R[i][c] * range(p).find((x) => (x * R[r][c]) % p === 1) : R[i][c] / R[r][c];
      for (let j = 0; j < R[i].length; j++) R[i][j] = p ? (((R[i][j] - f * R[r][j]) % p) + p) % p : R[i][j] - f * R[r][j];
    }
    r++;
  }
  return r;
};

// the game: the scissors never win against the plan, whatever they do, and the plan keeps its two trees
{
  const start = Array(10).fill(0);
  assert.equal(X.wires.length, 10);
  assert(X.twoTrees(start).every((t) => t.length === 5));
  assert(!X.cutterWins(start));
  const seen = new Set(), play = (s) => {
    if (seen.has(s.join())) return;
    seen.add(s.join());
    for (const w of free(s)) {
      const c = put(s, w, 1);
      assert.notEqual(X.over(c), "apart");
      const u = put(c, X.glue(c), 2);
      if (X.over(u) !== "joined") assert(X.twoTrees(u)), play(u);
    }
  };
  play(start);
  // with careless glue the machine with the scissors can win
  let lost = 0, won = 0;
  for (let k = 0; k < 200; k++) {
    let s = start;
    for (;;) {
      s = put(s, X.cut(s), 1);
      if (X.over(s) === "apart") { lost++; break; }
      const f = free(s);
      s = put(s, f[int(f.length)], 2);
      if (X.over(s) === "joined") { won++; break; }
    }
  }
  assert(lost > 20 && won > 0, `${lost} ${won}`);
}

// the roads: greed is best, in every place, and the best prices are the same in all cheapest nets
{
  const trees = range(1 << 12).map((m) => range(12).filter((r) => (m >> r) & 1)).filter((b) => b.length === 6 && X.net(b).pieces === 1);
  const prices = (b) => b.map((r) => X.roads[r][1]).sort((x, y) => x - y), g = prices(X.greedy()), sum = (l) => l.reduce((a, b) => a + b, 0);
  assert.equal(g.length, 6);
  const lengthOf = (r) => { const [p, q] = [...X.roads[r][0]].map((n) => X.villages[n]); return Math.hypot(p[0] - q[0], p[1] - q[1]); };
  assert(range(12).every((r) => lengthOf(r) > 100));
  for (const t of trees) { prices(t).forEach((p, i) => assert(g[i] <= p)); if (sum(prices(t)) === sum(g)) assert.deepEqual(prices(t), g); }
  // independent modulo 2 exactly without a loop
  const names = Object.keys(X.villages);
  for (let k = 0; k < 500; k++) {
    const b = range(12).filter(() => rnd() < 0.4), rows = b.map((r) => names.map((n) => +X.roads[r][0].includes(n)));
    assert.equal(rank(rows, 2) === b.length, X.net(b).loops === 0);
  }
}

// six lines
for (const h of [(1 + Math.sqrt(5)) / 2, (Math.sqrt(5) - 1) / 2]) {
  const L = X.sixLines(h), [a, b] = X.angles(h);
  close(a, b), close(Math.cos((a * Math.PI) / 180), 1 / Math.sqrt(5));
  L.forEach((u, i) => L.slice(i + 1).forEach((v) => close(Math.abs(u.reduce((s, x, k) => s + x * v[k], 0)), 1 / Math.sqrt(5))));
  assert.equal(rank(L.map((u) => u.flatMap((x) => u.map((y) => x * y)))), 6);
}
for (const h of [0.3, 1, 2]) { const L = X.sixLines(h), A = X.angles(h), all = L.flatMap((u, i) => L.slice(i + 1).map((v) => (Math.acos(Math.min(1, Math.abs(u.reduce((s, x, k) => s + x * v[k], 0)))) * 180) / Math.PI)); assert.equal(all.filter((x) => Math.abs(x - A[0]) < 1e-6).length, 3); assert.equal(all.filter((x) => Math.abs(x - A[1]) < 1e-6).length, 12); }
{
  const L = range(8).flatMap((i) => range(7 - i, i + 1).map((j) => range(8).map((k) => (k === i || k === j ? 3 : -1)))), dot = (u, v) => u.reduce((s, x, k) => s + x * v[k], 0);
  assert.equal(L.length, 28), assert.equal(rank(L), 7);
  L.forEach((u, i) => (assert.equal(dot(u, u), 24), L.slice(i + 1).forEach((v) => assert.equal(Math.abs(dot(u, v)), 8))));
}

// the ninth point: seven to nine points leave 3, 2 and 2 dimensions, and every cubic through eight goes through the ninth
assert.equal(new Set(X.nine.map((p) => p.map((x) => x.toFixed(3)).join())).size, 9);
assert(X.nine.every(([x, y]) => Math.abs(x) < 1.4 && Math.abs(y) < 0.9));
for (let i = 0; i < 9; i++) {
  const c = X.cubics(X.nine.filter((_, k) => k !== i));
  assert.equal(c.length, 2);
  for (const p of c) close(p.reduce((s, x, k) => s + x * X.terms(...X.nine[i])[k], 0), 0, 1e-6);
}
for (let k = 0; k < 100; k++) { const s = range(9).filter(() => rnd() < 0.6); assert.equal(X.cubics(s.map((i) => X.nine[i])).length, 10 - Math.min(8, s.length)); }
// Pascal
for (let k = 0; k < 300; k++) { const m = X.meetings(range(6).map(() => rnd() * 6.28)); if (m.every((p) => p && Math.hypot(...p) < 3000)) close(X.off(m), 0, 1e-4); }
{ const m = X.meetings(X.startHexagon); assert(m.every((p) => p && p[0] > 5 && p[0] < 695 && p[1] > 5 && p[1] < 455)); }

// sums of powers
assert.equal(range(1000, 1).reduce((s, k) => s + BigInt(k) ** 10n, 0n), 91409924241424243424241924242500n);
assert.deepEqual(X.growth([1, 3, 2]), X.squares);
{
  let hits = 0;
  for (let a = -6; a <= 6; a++) for (let b = -6; b <= 6; b++) for (let c = -6; c <= 6; c++) {
    const g = X.growth([a, b, c]);
    if (g.every((v, i) => v === X.squares[i])) hits++;
    for (const x of [0, 1, 2.5]) close(X.valueOf([a, b, c], x + 1) - X.valueOf([a, b, c], x), (g[0] + g[1] * x + g[2] * x * x) / 6);
  }
  assert.equal(hits, 1);
}
{ const w = Math.cbrt(2); close(1 / (1 + w + w * w), w - 1); }

// cards: nine without a line exist, ten do not (all choices, with the first two cards fixed by symmetry are not needed: a search over all places)
{
  const allowed = (set, k) => set.every((i, a) => set.slice(a + 1).every((j) => X.third(i, j) !== k));
  let best = 0;
  // every set without a line can be moved so that the place 0 is in it
  const go = (set, from) => { best = Math.max(best, set.length); if (set.length + (27 - from) <= Math.max(best, 9)) return; for (let k = from; k < 27; k++) if (allowed(set, k)) go([...set, k], k + 1); };
  go([0], 1);
  assert.equal(best, 9);
  for (let k = 0; k < 2000; k++) { const [x, y, z] = [int(27), int(27), int(27)], D = [x, y, z].map(X.digits), zero = range(3).every((i) => (D[0][i] + D[1][i] + D[2][i]) % 3 === 0); if (x !== y && y !== z && x !== z) assert.equal(zero, range(3).every((i) => [1, 3].includes(new Set(D.map((d) => d[i])).size))); else assert.equal(zero, x === y && y === z); }
}
// the bound
assert((1 + 0.6 + 0.36) / 0.6 ** (2 / 3) < 2.756);
for (let n = 1; n <= 12; n++) { let c = [1]; for (let i = 0; i < n; i++) c = range(c.length + 2).map((k) => (c[k] ?? 0) + (c[k - 1] ?? 0) + (c[k - 2] ?? 0)); const M = c.reduce((s, v, k) => (3 * k <= 2 * n ? s + v : s), 0); assert(M <= 2.756 ** n); }
for (let s = 0; s < 3; s++) assert.equal((((1 - s * s) % 3) + 3) % 3, s ? 0 : 1);

// problems: needles for p = 3 (all sets of five points), relations of drawn curves, arrows that push away
{
  const L = [[1, 0], [0, 1], [1, 1], [1, 2]].map((v) => range(9).map((u) => range(3).map((t) => ((Math.floor(u / 3) + t * v[0]) % 3) * 3 + ((u % 3) + t * v[1]) % 3)));
  let least = 9;
  for (let m = 0; m < 512; m++) if (L.every((ls) => ls.some((l) => l.every((p) => (m >> p) & 1)))) least = Math.min(least, m.toString(2).replaceAll("0", "").length);
  assert(least >= 6);
}
for (let n = 1; n < 7; n++) { const U = range(n + 1).map((i) => range(n + 1).map((k) => (i === k ? n : -1))); assert.equal(rank(U), n); U.forEach((u, i) => U.slice(i + 1).forEach((v) => assert.equal(u.reduce((s, x, k) => s + x * v[k], 0), -(n + 1)))); }
console.log("dimension: all numbers agree");
