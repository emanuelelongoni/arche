// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";

// windmills: both rules are involutions, recutting keeps the outline, and one is alone for a prime
const cells = (t, m) => {
  const s = new Set();
  for (const [a, b, w, h] of X.parts(t, m)) for (let i = 0; i < 2 * w; i++) for (let j = 0; j < 2 * h; j++) s.add(`${2 * a + i},${2 * b + j}`);
  return s;
};
const prime = (n) => n > 1 && Array.from({ length: Math.floor(Math.sqrt(n)) - 1 }, (_, i) => i + 2).every((d) => n % d);
let firstShort = 0;
for (let n = 5; n < 420; n += 4) {
  if (Number.isInteger(Math.sqrt(n))) continue;
  const all = X.windmills(n), has = (t) => all.some((u) => X.same(u, t));
  let alone = 0;
  for (const t of all) {
    const r = X.recut(t);
    assert(has(r) && X.same(X.recut(r), t) && has(X.swap(t)));
    alone += X.same(r, t);
    if (n < 120) {
      const a = cells(t, 1), b = cells(r, X.turns(t) ? -1 : 1);
      assert.equal(a.size, 4 * n);
      assert.deepEqual([...a].sort(), [...b].sort());
    }
  }
  let half = 0, two = 0;
  for (let d = 1; d * d < n; d++) half += n % d === 0;
  for (let d = 1; d * d < n; d++) two += Number.isInteger(Math.sqrt(n - d * d));
  assert.equal(alone, half);
  if (half % 2) assert(two > 0);
  if (prime(n)) {
    assert.equal(alone, 1);
    assert.equal(all.filter(([, y, z]) => y === z).length, 1);
    let t = [1, 1, (n - 1) / 4], seen = 1;
    for (let k = 0; ; k++, seen++) {
      const u = k % 2 ? X.recut(t) : X.swap(t);
      if (X.same(u, t)) break;
      t = u;
    }
    assert.equal(t[1], t[2]);
    if (seen < all.length && !firstShort) firstShort = n;
  }
}
assert.equal(firstShort, 229);
assert.equal(408 ** 2 + 913 ** 2, 1000033);
for (let p = 3; p < 200; p += 2) if (prime(p)) assert.equal(Array.from({ length: p }, (_, x) => (x * x + 1) % p).includes(0), p % 4 === 1);

// Sperner
for (let k = 0; k < 400; k++) {
  const n = 6, { points, cells: all } = X.triangle(n), lab = {};
  for (const p of points) {
    const may = X.allowed(p, n);
    lab[p.join()] = may[Math.floor(Math.random() * may.length)];
  }
  assert.equal(all.length, n * n);
  assert.equal(all.filter((c) => X.full(c, lab)).length % 2, 1);
  const out = X.outer(n, lab);
  assert.equal(out.length % 2, 1);
  assert(out.some((d) => X.corridor(d, all, lab).end));
}

// round trips of the cube: every road lies on four, and doors lead back
{
  let trips = 0;
  const grow = (p) => {
    if (p.length === 8) {
      const { trip, doors } = X.ends(p);
      trips += trip;
      assert.equal(doors.length, trip ? 1 : 2);
      for (const d of doors) {
        assert.equal(new Set(d.path).size, 8);
        d.path.forEach((v, i) => i && assert(X.cube[d.path[i - 1]].includes(v)));
        assert(X.ends(d.path).doors.some((e) => X.same(e.path, p)));
      }
      return;
    }
    for (const v of X.cube[p[p.length - 1]]) if (!p.includes(v)) grow([...p, v]);
  };
  X.cube.forEach((r, u) => r.forEach((v) => ((trips = 0), grow([u, v]), assert.equal(trips, 4))));
}

// beads and rings
for (const [n, k] of [[2, 2], [3, 3], [5, 3], [7, 2]]) assert(X.lots(n, k).every((l) => l.length === n || l.length === 1));
assert(X.lots(4, 2).some((l) => l.length === 2));
for (const [gens, m, three] of [[[[1, 2, 0], [1, 0, 2]], 6, 3], [[[1, 2, 0, 3], [1, 0, 3, 2]], 12, 9], [[[1, 2, 3, 4, 5, 6, 0]], 7, 1]]) {
  const g = X.group(gens);
  assert.equal(g.names.length, m);
  assert.equal(g.mul.filter((r, x) => g.mul[r[x]][x] === 0).length, three);
}
const choose = (n, k) => Array.from({ length: k }, (_, i) => i).reduce((c, i) => (c * BigInt(n - i)) / BigInt(i + 1), 1n);
assert.equal(choose(24, 8), 735471n);
assert.equal(choose(100, 10), 17310309456440n);
assert(choose(100, 10) < 2n ** 44n);
for (const p of [2, 3, 5, 7, 11]) assert.equal((choose(2 * p, p) - 2n) % BigInt(p * p), 0n);
assert.equal((2n ** 341n - 2n) % 341n, 0n);
