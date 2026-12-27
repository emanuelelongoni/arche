// Tests the pilots: node check.mjs. The words, the links, the parts of the text, and by numbers what the pieces and the texts say.
import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
import * as X from "./math.js";
const here = import.meta.dirname, root = path.join(here, "../../../..");
const near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

const pieces = fs.readFileSync(path.join(here, "pieces.js"), "utf8");
for (const f of ["one-left-over", "again-and-again"]) {
  const t = fs.readFileSync(path.join(here, `${f}.md`), "utf8");
  for (const [, id] of t.matchAll(/R:([\w.-]+)/g)) assert(fs.existsSync(path.join(root, "library/developments", `${id}.md`)), `no reading ${id}`);
  for (const [, id] of t.matchAll(/^:::piece (\w+)/gm)) assert(new RegExp(`^  ${id}\\(box\\)`, "m").test(pieces), `no piece ${id}`);
  const ids = [...t.matchAll(/^:::try (\w+)/gm)].map((m) => m[1]);
  assert.equal(new Set(ids).size, ids.length, "two tasks with one name");
  for (const [b] of t.matchAll(/^:::try [\s\S]*?^:::$/gm)) assert.equal(b.match(/^\+\+\+ Ours$/gm)?.length, 1, b.slice(0, 40));
  assert.equal(t.match(/^:::\w/gm).length, t.match(/^:::$/gm).length);
  assert(!/[—–]/.test(t), "a dash");
  assert.equal((t.replace(/\$\$[\s\S]*?\$\$/g, "").match(/\$/g) ?? []).length % 2, 0, "an open $");
  const words = t.replace(/^:::.*$/gm, " ").replace(/\$\$?[^$]*\$\$?/g, " x ").split(/\s+/).filter((w) => /\w/.test(w)).length;
  console.log(f, words, "words, a formula counted as one,", ids.length, "tasks");
}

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

// walks
const run = (f, x, n) => {
  for (let i = 0; i < n; i++) x = f(x);
  return x;
};
near(run(Math.cos, 0, 100), 0.7390851332, 1e-10);
near(run(Math.sin, 1, 10), 0.46, 0.005);
near(run(Math.sin, 1, 100), 0.169, 0.0005);
near(run(Math.sin, 1, 1000), 0.0546, 0.00005);
const need = (q, c) => Math.ceil(Math.log((1e-10 * (1 - q)) / c) / Math.log(q));
assert.deepEqual([need(Math.sin(1), 1), need(0.0934, 0.0934), need(0.967, 0.967)], [145, 9, 787]);
const count = (f, x, p) => {
  let n = 0;
  while (Math.abs(x - p) > 1e-10) (x = f(x)), n++;
  return n;
};
assert.equal(count(Math.cos, 1, 0.7390851332151607), 55);
const K = (M) => (E) => M + 0.967 * Math.sin(E), Nk = (M) => (E) => E - (E - 0.967 * Math.sin(E) - M) / (1 - 0.967 * Math.cos(E));
near(X.kepler(1, 0.967), 1.911, 0.001);
assert.deepEqual([count(K(1), 1, X.kepler(1, 0.967)), count(K(0.1), 0.1, X.kepler(0.1, 0.967)), count(Nk(0.1), 1, X.kepler(0.1, 0.967))], [20, 64, 4]);
assert.equal(X.presses(1.15), null);
assert(X.presses(2.4) < X.presses(2) && X.presses(2.4) < X.presses(3));
for (const r of [3.1, 3.3, 3.44]) {
  const a = run((x) => r * x * (1 - x), 0.2, 20000), b = r * a * (1 - a);
  near(a + b, (r + 1) / r, 1e-6);
  near(a * b, (r + 1) / r ** 2, 1e-6);
  near(r * r * (1 - 2 * a) * (1 - 2 * b), 4 + 2 * r - r * r, 1e-5);
}
{
  const N = 300, h = 1 / N;
  let y = Array(N + 1).fill(5);
  for (let i = 0; i < 25; i++) y = X.integrate((t, v) => v, 1, y, h);
  near(y[N], Math.E, 1e-4);
}
for (const m of Object.values(X.machines)) for (const f of m) assert(X.factor(f) < 0.9);
// the pictures lie on the sheet
for (const m of Object.values(X.machines)) {
  let p = [0.5, 0.5];
  for (let i = 0; i < 20000; i++) {
    p = X.apply(m[Math.floor(Math.random() * m.length)], p);
    assert(p.every((v) => v > -0.001 && v < 1.001), p.join());
  }
}
assert.equal(X.basin(2, 0.01)[0], 0);
console.log("all right");
