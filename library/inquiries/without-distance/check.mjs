// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, key } = X;
let seed = 5;
const any = (n) => (seed = (seed * 48271) % 2147483647) % n;

// the ring of four stones
const mid = key(3, 3);
assert(!X.wet(X.ring4, 4).has(mid) && X.wet(X.ring4, 8).has(mid));
assert.equal(X.groups(X.ring4, 4), 4);
assert.equal(X.groups(X.ring4, 8), 1);
assert(!X.wet(X.ring8, 8).has(mid) && X.groups(X.ring8, 4) === 1);

// the wall or the way: every 3 by 3 board, and some larger ones; with the same rule for both it fails
let none = 0, two = 0;
for (let m = 0; m < 512; m++) {
  const b = new Set(range(9).filter((i) => (m >> i) & 1).map((i) => key(i % 3, Math.floor(i / 3))));
  const [x, y] = X.ways(b, 3, 3);
  assert(x !== y);
  const [u, v] = X.ways(b, 3, 3, 4, 4), [p, q] = X.ways(b, 3, 3, 8, 8);
  none += !u && !v;
  two += p && q;
}
assert(none > 0 && two > 0);
for (let k = 0; k < 300; k++) {
  const w = 1 + any(7), h = 1 + any(7), b = new Set(range(w * h).filter(() => any(2)).map((i) => key(i % w, Math.floor(i / w))));
  const [x, y] = X.ways(b, w, h);
  assert(x !== y);
}

// who owns the corner: pieces of cells against pieces of squares
for (let k = 0; k < 200; k++) {
  const w = 5, h = 4, squares = range(w * h).filter(() => any(2)), at = (i) => [i % w, Math.floor(i / w)];
  const faces = new Set(squares.map(at).map(([x, y]) => key(2 * x + 1, 2 * y + 1))), b = new Set(squares.map(at).map(([x, y]) => key(x, y))), white = new Set(range(w * h).map(at).map(([x, y]) => key(x, y)).filter((c) => !b.has(c)));
  for (const wins of ["black", "white"]) {
    const on = X.owned(w, h, faces, wins), off = X.board(w, h).filter((c) => !on.has(c));
    assert.equal(X.pieces(on), X.groups(b, wins === "black" ? 8 : 4));
    assert.equal(X.pieces(off), X.groups(white, wins === "black" ? 4 : 8));
  }
}

// the relation of cells is one
{
  const all = X.board(2, 2);
  for (const a of all) for (const b of all) for (const c of all) if (X.rim(a, b) && X.rim(b, c)) assert(X.rim(a, c));
  assert.equal(all.filter((c) => X.rim("2 2", c)).length, 9);
}

// stripping: the number left does not depend on the order; a square and a row come down to one cell, a ring does not
for (const [name, n] of [["square", 1], ["row", 1], ["ring", 8]]) {
  const cells = [...X.closure(X.shapes[name])];
  for (let k = 0; k < 12; k++) assert.equal(X.strip(cells, X.rim, (l) => l[any(l.length)]).length, n, name);
}
// circles of 4 and of 6 cells
const circle = (n) => [range(n), (a, b) => a === b || (a % 2 === 0 && ((a + 1) % n === b || (b + 1) % n === a))];
for (const n of [4, 6, 8]) assert.equal(X.strip(...circle(n)).length, n);
const maps = (n, m) => {
  const [, le] = circle(n), [cells, lf] = circle(m), turns = new Set();
  const go = (f) => {
    if (f.length === n) {
      if (range(n).every((a) => range(n).every((b) => !le(a, b) || lf(f[a], f[b])))) {
        let s = 0;
        range(n).forEach((i) => (s += ((f[(i + 1) % n] - f[i] + m + 1) % m) - 1));
        turns.add(s / m);
      }
      return;
    }
    for (const c of cells) go([...f, c]);
  };
  go([]);
  return turns;
};
assert(maps(6, 4).has(1) && [...maps(6, 4)].every(Number.isInteger));
assert.deepEqual([...maps(4, 6)], [0]);

// all spaces with up to 4 points: how many, and those with at most 3 that hang together come down to one cell
const spaces = (n) => {
  const off = range(n * n).filter((i) => Math.floor(i / n) !== i % n), out = [];
  for (let m = 0; m < 1 << off.length; m++) {
    const r = range(n).map((i) => range(n).map((j) => i === j));
    off.forEach((i, k) => (r[Math.floor(i / n)][i % n] = !!((m >> k) & 1)));
    if (range(n).every((a) => range(n).every((b) => !r[a][b] || range(n).every((c) => !r[b][c] || r[a][c])))) out.push(r);
  }
  return out;
};
const hangs = (r) => { const s = new Set([0]); for (let k = 0; k < r.length; k++) r.forEach((l, a) => l.forEach((v, b) => v && (s.has(a) && s.add(b), s.has(b) && s.add(a)))); return s.size === r.length; };
const count = [1, 2, 3, 4].map((n) => spaces(n).length);
assert.deepEqual(count, [1, 4, 29, 355]);
for (const n of [1, 2, 3, 4]) for (const r of spaces(n)) if (hangs(r)) {
  const le = (a, b) => r[a][b], left = X.strip(range(n), le).length;
  assert(left === 1 || (n === 4 && left === 4));
  // a space that comes down to one cell: one guard wins
  const net = range(n).map((a) => range(n).filter((b) => a !== b && (r[a][b] || r[b][a])));
  if (left === 1) assert.equal(X.stripTown(net).length, 1);
}
assert.equal((6942 - 2) % 5, 0);
assert.equal((9535241 - 2) % 7, 0);

// guard and thief: every town with up to 5 places, stripping against playing
for (const n of [1, 2, 3, 4, 5]) {
  const e = range(n).flatMap((a) => range(a).map((b) => [a, b]));
  for (let m = 0; m < 1 << e.length; m++) {
    const net = range(n).map(() => []);
    e.forEach(([a, b], k) => (m >> k) & 1 && (net[a].push(b), net[b].push(a)));
    const T = X.chase(net), wins = T.some((l) => l.every((v) => v < Infinity));
    assert.equal(wins, X.stripTown(net).length === 1);
  }
}
assert.equal(X.stripTown(X.towns.king).length, 1);
assert.equal(X.stripTown(X.towns.streets).length, 16);
assert(X.chase(X.towns.star).every((l) => l.includes(Infinity)));
// the star: three neighbours each, no ring of three or four; no place from which two guards threaten all
{
  const P = X.towns.star, close = P.map((l, i) => [i, ...l]);
  assert(P.every((l) => l.length === 3));
  for (let a = 0; a < 10; a++) for (let b = 0; b < a; b++) {
    const common = P[a].filter((u) => P[b].includes(u)).length;
    assert.equal(common, P[a].includes(b) ? 0 : 1);
    for (let v = 0; v < 10; v++) if (v !== a && v !== b) assert(P[v].some((u) => !close[a].includes(u) && !close[b].includes(u)));
  }
}

// shapes of words
assert.equal(X.many.reduce((a, b) => a + b), 256);
assert.equal(X.many[8], 2);
assert.equal(X.shape(parseInt("00010110", 2)), 3);
for (const p of range(8, 1)) for (const q of range(8, 1)) assert.equal(X.pairs[p][q], X.pairs[q][p]);
assert.equal(X.share(8, 4), 1 / 4);
assert(X.share(4, 8) < 0.01 && X.share(4, 2) > 1 / 6 && X.share(8, 2) === 0);
