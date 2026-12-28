// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";

const order = (n) => Array.from({ length: n }, (_, i) => (i + 1) % n);
const shuffled = (n) => Array.from({ length: n }, (_, i) => i).sort(() => Math.random() - 0.5);

// A swap changes the number of rings by one: all swaps of all arrangements of six things
const perms = (a) => (a.length < 2 ? [a] : a.flatMap((x, i) => perms([...a.slice(0, i), ...a.slice(i + 1)]).map((r) => [x, ...r])));
for (const p of perms([0, 1, 2, 3, 4, 5]))
  for (let i = 0; i < 6; i++) for (let j = 0; j < i; j++) {
    const q = [...p];
    [q[i], q[j]] = [q[j], q[i]];
    const ring = X.rings(p).find((r) => r.includes(i));
    assert.equal(X.rings(q).length - X.rings(p).length, ring.includes(j) ? 1 : -1);
  }
// The three positions of the frame, by the parity of the swaps and of the way of the hole
const ordered = order(16), colour = (i) => ((i % 4) + Math.floor(i / 4)) % 2;
const allowed = (p) => X.even(ordered, p) === (colour(X.holeAt(p)) === colour(15));
assert(!allowed([15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]));
assert(!allowed([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]));
assert(allowed([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 13, 0]));
assert(!allowed([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 0]));
let half = 1n;
for (let i = 3n; i <= 16n; i++) half *= i;
assert.equal(half, 10461394944000n);

// Pegs: sixteen patterns, lines of three with none or two marks, the full boards, the five places, the game
const patterns = Array.from({ length: 16 }, (_, k) => X.pattern([k & 1, (k >> 1) & 1, (k >> 2) & 1, (k >> 3) & 1]));
const small = [-1, 0, 1].flatMap((x) => [-1, 0, 1].map((y) => [x, y]));
assert.equal(new Set(patterns.map((p) => small.map(([x, y]) => +p(x, y)).join(""))).size, 16);
for (const french of [false, true]) {
  const all = X.board(french), on = new Set(all.map(String));
  assert.equal(all.length, french ? 37 : 33);
  for (const [x, y] of all) for (const [i, j] of [[1, 0], [0, 1]]) if (on.has(`${x + i},${y + j}`) && on.has(`${x + 2 * i},${y + 2 * j}`))
    for (const p of patterns) assert([0, 2].includes([0, 1, 2].filter((k) => p(x + k * i, y + k * j)).length));
  const begin = new Set([...on].filter((k) => k !== "0,0"));
  const last = all.filter(([x, y]) => patterns.every((p) => X.marked(p, begin) % 2 === +p(x, y))).map(String).sort();
  assert.deepEqual(last, french ? [] : ["-3,0", "0,-3", "0,0", "0,3", "3,0"]);
}
const middle = X.board().filter(([x, y]) => [[1, 0], [0, 1]].some(([i, j]) => X.board().some((p) => String(p) === `${x + i},${y + j}`) && X.board().some((p) => String(p) === `${x - i},${y - j}`)));
assert.equal(middle.length, 33 - 8);
for (const turn of [false, true]) {
  let pegs = new Set(X.board().map(String).filter((k) => k !== "0,0"));
  X.GAME.forEach((j, i) => {
    if (turn && i === X.GAME.length - 1) j = [j[1], j[0], j[0].split(",").map((v, k) => 2 * +v - +j[1].split(",")[k]).join()];
    assert(X.jumps(X.board(), pegs).some((g) => String(g) === String(j)));
    pegs = X.jump(pegs, j);
  });
  assert.equal(pegs.size, 1);
  assert(turn ? ["3,0", "-3,0", "0,3", "0,-3"].includes([...pegs][0]) : pegs.has("0,0"));
}
const three = new Set(["0,0", "3,0", "-3,0"]);
assert.equal(X.jumps(X.board(), three).length, 0);
for (const p of patterns) assert.equal(X.marked(p, three) % 2, +p(0, 0));

// The triangle of pegs: every game from the empty top
const T = [0, 1, 2, 3, 4].flatMap((r) => Array.from({ length: r + 1 }, (_, k) => [r, k])), at = new Map(T.map((p, i) => [String(p), i]));
const TJ = T.flatMap(([r, k], i) => [[0, 1], [0, -1], [1, 0], [-1, 0], [1, 1], [-1, -1]].flatMap(([a, b]) => {
  const u = at.get(`${r + a},${k + b}`), v = at.get(`${r + 2 * a},${k + 2 * b}`);
  return u === undefined || v === undefined ? [] : [[i, u, v]];
}));
for (const j of TJ) assert.equal(new Set(j.map((i) => (T[i][0] + T[i][1]) % 3)).size, 3);
assert.deepEqual([0, 1, 2].map((c) => T.filter(([r, k]) => (r + k) % 3 === c).length), [5, 5, 5]);
let boards = new Set([32766]);
for (let n = 14; n > 1; n--) {
  const next = new Set();
  for (const s of boards) for (const [a, b, c] of TJ) if ((s >> a) & 1 && (s >> b) & 1 && !((s >> c) & 1)) next.add(s ^ (1 << a) ^ (1 << b) ^ (1 << c));
  boards = next;
}
assert.deepEqual([...boards].map((s) => String(T[Math.log2(s)])).sort(), ["0,0", "3,0", "3,3", "4,2"]);
assert.deepEqual(T.filter(([r, k]) => (r + k) % 3 === 0).map(String), ["0,0", "2,1", "3,0", "3,3", "4,2"]);

// Small frames and nets, by going through everything
const orders = (n, lines, hole = 0) => X.home(X.reach(X.net(n, lines), Array.from({ length: n }, (_, i) => (i === hole ? 0 : i || hole))), hole);
assert.equal(orders(4, X.frameLines(2, 2)), 3);
assert.equal(orders(6, X.frameLines(2, 3)), 60);
assert.equal(orders(8, X.frameLines(2, 4)), 2520);
const cube = [], corner = (i) => [i & 1, (i >> 1) & 1, (i >> 2) & 1];
for (let i = 0; i < 8; i++) for (let j = 0; j < i; j++) if (corner(i).filter((c, k) => c !== corner(j)[k]).length === 1) cube.push([j, i]);
assert.equal(orders(8, cube), 2520);
assert.equal(orders(8, [...cube, [0, 3]]), 5040);
const ring = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]];
assert.equal(orders(6, ring), 5);
assert.equal(orders(6, [...ring, [0, 2]]), 120);
assert.equal(orders(6, [...ring, [0, 3]]), 60);
assert.equal(orders(6, [...ring, [0, 3], [1, 3]]), 120);
assert.equal(orders(5, [[0, 1], [1, 2], [2, 0], [0, 3], [3, 4], [4, 0]]), 4);

// Rounds of three that hang together make every even arrangement; two rounds undone in the wrong order make a round of three
const close = (gens, n) => {
  const id = Array.from({ length: n }, (_, i) => i), seen = new Set([id.join()]), list = [id];
  for (const p of list) for (const g of gens) {
    const q = p.map((x) => g[x]);
    if (!seen.has(q.join())) seen.add(q.join()), list.push(q);
  }
  return list.length;
};
const cycle = (n, c) => Array.from({ length: n }, (_, i) => (c.includes(i) ? c[(c.indexOf(i) + 1) % c.length] : i));
assert.equal(close([cycle(7, [0, 1, 2]), cycle(7, [2, 3, 4]), cycle(7, [4, 5, 6])], 7), 2520);
assert.equal(close([cycle(6, [0, 1, 2]), cycle(6, [1, 2, 3]), cycle(6, [3, 4, 5])], 6), 360);
const after = (...ps) => ps.reduce((a, b) => a.map((x) => b[x]));
const back = (p) => p.map((_, i) => p.indexOf(i));
assert.deepEqual(after(cycle(5, [0, 2, 3]), back(cycle(5, [1, 2, 3]))), cycle(5, [0, 1, 3]));
for (const [a, b] of [[2, 2], [3, 5], [5, 5], [6, 2]]) {
  // y is 0, the left ring moves y and a-1 more, the right one y and b-1 more
  const n = a + b - 1, L = cycle(n, Array.from({ length: a }, (_, i) => i)), R = cycle(n, [0, ...Array.from({ length: b - 1 }, (_, i) => a + i)]);
  const all = after(L, R, back(L), back(R)), l = back(L)[0], r = back(R)[0];
  assert.deepEqual(all, cycle(n, [0, r, l]));
}
const two = X.net(10, [[0, 1], [0, 2], [2, 3], [3, 4], [4, 5], [5, 1], [0, 6], [6, 7], [7, 8], [8, 9], [9, 1]]);
const four = X.walk([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], two, [1, 5, 4, 3, 2, 0, 1, 9, 8, 7, 6, 0, 2, 3, 4, 5, 1, 0, 6, 7, 8, 9, 1, 0]);
assert.equal(four.filter((t, i) => t !== i).length, 3);
// Small nets that begin with two rings with a common line and grow by one ear: the law on ears
const isEven = (n, lines) => {
  const side = Array(n).fill(-1);
  side[0] = 0;
  for (let k = 0; k < n; k++) for (const [a, b] of lines) if (side[a] >= 0) { if (side[b] === side[a]) return false; side[b] = 1 - side[a]; } else if (side[b] >= 0) side[a] = 1 - side[b];
  return true;
};
for (let left = 3; left <= 4; left++) for (let right = 3; right <= 4; right++) for (let m = 1; m <= 2; m++) {
  const n = left + right - 2;
  const base = [[0, 1]];
  let last = 0;
  for (let i = 2; i < left; i++) base.push([last, i]), (last = i);
  base.push([last, 1]), (last = 0);
  for (let i = left; i < n; i++) base.push([last, i]), (last = i);
  base.push([last, 1]);
  if (n + m > 7) continue;
  for (let u = 0; u < n; u++) for (let v = 0; v < u; v++) {
    const ear = m === 1 ? [[u, n], [n, v]] : [[u, n], [n, n + 1], [n + 1, v]], all = [...base, ...ear], fact = [1, 1, 2, 6, 24, 120, 720][n + m - 1];
    assert.equal(orders(n + m, all), isEven(n + m, all) ? fact / 2 : fact);
  }
}

// The net with seven places
const near = X.net(7, X.SEVEN.lines), far = X.reach(near, [0, 1, 2, 3, 4, 5, 6]), value = [null, 5, 0, 1, 2, 3, 4];
assert.equal(far.size, 840);
const homes = [...far.keys()].map((k) => k.split(",").map(Number)).filter((p) => p[0] === 0);
assert.equal(homes.length, 120);
// f[z]: where the tile from z has gone
const moved = (p) => { const f = []; p.forEach((t, i) => t && (f[value[t]] = value[i])); return f; };
const long = moved(X.walk([0, 1, 2, 3, 4, 5, 6], near, [6, 5, 4, 3, 2, 0])), short = moved(X.walk([0, 1, 2, 3, 4, 5, 6], near, [1, 4, 3, 2, 0]));
const at6 = [0, 1, 2, 3, 4, 5];
assert.deepEqual(long, at6.map((z) => X.fraction([1, 1, 0, 1], z)));
assert.deepEqual(short, at6.map((z) => X.fraction([0, 3, 1, -2], z)));
const fractions = new Set();
for (let k = 0; k < 625; k++) {
  const m = [k % 5, Math.floor(k / 5) % 5, Math.floor(k / 25) % 5, Math.floor(k / 125)];
  if ((m[0] * m[3] - m[1] * m[2]) % 5) fractions.add(at6.map((z) => X.fraction(m, z)).join());
}
const done = homes.map(moved);
assert.deepEqual([...fractions].sort(), done.map(String).sort());
assert.equal(done.filter((f) => (6 - X.rings(f).length) % 2 === 0).length, 60);
for (const f of done) assert(f.filter((v, z) => v === z).length < 3 || f.every((v, z) => v === z));
for (const f of done) for (const c of perms([0, 1, 2, 5]).concat(perms([1, 3, 4, 5]), perms([0, 2, 3, 4]))) assert.equal(X.cross(...c), X.cross(...c.map((z) => f[z])));
assert.equal(X.cross(5, 0, 1, 2), 2);
assert.equal(X.cross(5, 1, 0, 2), 4);
const seen = new Set();
let classes = 0;
for (const p of perms([1, 2, 3, 4, 5, 6])) if (!seen.has(p.join())) classes++, [...X.reach(near, [0, ...p]).keys()].forEach((k) => k[0] === "0" && seen.add(k.slice(2)));
assert.equal(classes, 6);

// Symmetric maps of the circle, the zeros, and the powers
for (let extra = -2; extra <= 2; extra++) {
  assert(Math.abs(X.angle(extra, 0.3, 1) - X.angle(extra, 0.3, 0) - X.degree(extra)) < 1e-9);
  for (const t of [0, 0.07, 0.31, 0.62]) { const d = X.angle(extra, 0.3, t + 0.2) - X.angle(extra, 0.3, t) - 0.2; assert(Math.abs(d - Math.round(d)) < 1e-6); }
}
assert.equal(X.roundsAt(0), 1);
assert.equal(X.roundsAt(0.49), 1);
assert.equal(X.roundsAt(0.51), 6);
assert.equal(X.roundsAt(1), 6);
for (const s of [0.1, 0.5, 0.8]) for (const [x, y] of X.zerosAt(s)) {
  let a = 1, b = 0;
  for (let i = 0; i < 5; i++) [a, b] = [a * x - b * y, a * y + b * x];
  assert(Math.hypot(1 - s + s * a, s * b) < 1e-9);
}

// Lens spaces
assert.deepEqual(X.families(5), [[1, 4], [2, 3]]);
assert.deepEqual(X.families(13), [[1, 12], [2, 6, 7, 11], [3, 4, 9, 10], [5, 8]]);
assert.deepEqual(X.squares(5), [1, 4]);
assert.deepEqual(X.squares(7), [1, 2, 3, 4, 5, 6]);
assert.deepEqual(X.squares(13), [1, 3, 4, 9, 10, 12]);
assert(X.excluded(2, 1, 5) && !X.excluded(2, 1, 7) && X.excluded(2, 1, 13) && !X.excluded(5, 2, 13));
for (let p = 3; p < 40; p++) for (const q of X.units(p)) for (const r of X.units(p)) {
  // m with qm = rk, and km = 1 or -1, is the same as q = k^2 r or -k^2 r
  const possible = X.units(p).some((k) => { const m = (r * k * X.reciprocal(q, p)) % p; return [1, p - 1].includes((k * m) % p); });
  assert.equal(possible, !X.excluded(q, r, p));
  if (X.family(q, p).includes(r)) assert(!X.excluded(q, r, p));
}

// The knot
const { crossings } = X.drawing();
assert.deepEqual(crossings.map((c) => [c.upper, ...c.lower].join()).sort(), X.CROSSINGS.map(([u, a, b]) => [u, a, b].join()).sort());
for (const [n, c] of [[2, 2], [3, 3], [4, 4], [5, 25], [6, 6], [7, 7], [10, 50]]) assert.equal(X.colourings(n), c);

// The corners of a cube: a quarter turn of a side face changes the twists by 1, 2, 1, 2, one of the top or bottom not at all
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0), crossed = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const quarter = (axis, v) => { const k = dot(axis, v), c = crossed(v, axis); return v.map((_, i) => axis[i] * k + c[i]); }; // clockwise, seen from outside
const third = (c, v) => { // the next face at this corner, clockwise from outside
  const faces = [0, 1, 2].map((i) => [0, 1, 2].map((j) => (i === j ? c[i] : 0)));
  const f = faces.find((u) => String(u.map((x) => x + 0)) !== String(v.map((x) => x + 0)) && dot(crossed(v, u), c) < 0);
  return f;
};
const eq = (a, b) => a.every((x, i) => x === b[i]);
const twist = (c, sticker) => { let v = [0, 0, c[2]]; for (let k = 0; k < 3; k++) { if (eq(v, sticker)) return k; v = third(c, v); } throw Error("no twist"); };
const corners = [-1, 1].flatMap((x) => [-1, 1].flatMap((y) => [-1, 1].map((z) => [x, y, z])));
for (const axis of [[0, 0, 1], [0, 0, -1], [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0]]) for (let k = 0; k < 3; k++) {
  const change = corners.filter((c) => dot(c, axis) === 1).map((c) => {
    let v = [0, 0, c[2]];
    for (let i = 0; i < k; i++) v = third(c, v);
    return (twist(quarter(axis, c), quarter(axis, v)) - k + 3) % 3;
  });
  assert.deepEqual(change.sort(), axis[2] ? [0, 0, 0, 0] : [1, 1, 2, 2]);
}
