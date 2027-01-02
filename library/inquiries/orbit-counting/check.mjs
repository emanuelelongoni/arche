// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => Array.from({ length: n }, (_, i) => i), sum = (l) => l.reduce((a, b) => a + b, 0);

// squares with four digits
{
  const all = X.squares(), key = (s) => s.join("");
  assert(all.every(X.fits) && all.length === 288);
  eq(all.filter((s) => key(s.slice(0, 2)) === "01" && key(s.slice(4, 6)) === "23").length, 12);
  const steps = [(s) => X.swapRows(s, 0, 1), (s) => X.swapRows(s, 2, 3), X.swapHalves, X.turnOver, (s) => X.rename(s, 0, 1), (s) => X.rename(s, 1, 2), (s) => X.rename(s, 2, 3)];
  const seen = new Set(), sizes = [];
  for (const s of all) if (!seen.has(key(s))) {
    const list = [s], own = new Set([key(s)]);
    for (const t of list) for (const f of steps) {
      const u = f(t);
      if (!own.has(key(u))) own.add(key(u)), list.push(u);
    }
    own.forEach((k) => seen.add(k));
    sizes.push([list.length, ...new Set(list.map((t) => new Set(X.diagonals(t)).size))]);
  }
  eq(sizes.sort((a, b) => a[0] - b[0]), [[96, 1], [192, 2]]);
  // the 3072 moves are different, and how much each leaves alone
  const rows = X.permutations(4).filter((p) => p[0] >> 1 === p[1] >> 1), moves = [];
  for (const r of rows) for (const c of rows) for (const t of [0, 1]) moves.push(upto(16).map((k) => (t ? r[k & 3] * 4 + c[k >> 2] : r[k >> 2] * 4 + c[k & 3])));
  let none = 0, total = 0, whole = 0;
  for (const m of moves) for (const names of X.permutations(4)) {
    let f = 0;
    for (const s of all) if (m.every((from, k) => names[s[from]] === s[k])) f++;
    total += f;
    if (!f) none++;
    if (f === 288) whole++;
  }
  // only one move leaves all alone, so no two of them do the same
  eq([moves.length * 24, none, total / 3072, whole], [3072, 2574, 2, 1]);
}
assert(Math.abs(6670903752021072936960 / 1218998108160 - 5472447994) < 1 && 5472730538 / 5472447994 - 1 < 1 / 18000 && 5472730538 / 5472447994 - 1 > 1 / 20000);

// the cube
eq([X.TURNS.length, X.WITH_MIRRORS.length, X.FACE_TURNS.length], [24, 48, 24]);
for (const how of ["turns", "exchange", "mirror"]) eq(new Set(upto(256).map((x) => X.kindOf(x, how)[0])).size, X.KINDS[how]);
{
  const shape = {};
  for (const g of X.TURNS) (shape[X.cycles(g).map((c) => c.length).sort().join("")] ??= []).push(g);
  eq(Object.fromEntries(Object.entries(shape).map(([k, l]) => [k, l.length])), { 11111111: 1, 1133: 8, 2222: 9, 44: 6 });
  eq((256 + 24 + 48 + 128 + 96) / 24, 23), eq((552 + 168) / 48, 15);
  // right, back, up: corners 0, 1, 3, 7
  const way = 1 | 2 | 8 | 128, a = X.kindOf(way, "turns"), b = X.kindOf(way, "mirror");
  eq(b.length, 2 * a.length);
  eq(upto(256).filter((x) => X.kindOf(x, "turns").length < X.kindOf(x, "mirror").length).length, b.length);
}
// lines on a face
{
  let bad = 0;
  for (let x = 0; x < 16; x++) {
    const inside = upto(4).map((i) => ((x >> i) & 1) === 1), out = inside.map((v) => !v), key = (l) => l.map(String).sort().join("|");
    if (key(X.faceLines(inside, "inside")) !== key(X.faceLines(inside, "outside"))) bad++;
    eq(key(X.faceLines(inside, "inside")), key(X.faceLines(out, "outside")));
  }
  eq(bad, 2);
}

// nets
eq(upto(9).map((i) => Number(X.nets(i + 1))), [1, 2, 4, 11, 34, 156, 1044, 12346, 274668]);
eq(X.nets(20), 645490122795799841856164638490742749440n);
eq(1024 + 10 * 128 + 15 * 64 + 20 * 16 + 20 * 8 + 30 * 8 + 24 * 4, 4080);
{
  const types = [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]];
  eq(types.map(X.pairCycles), [10, 7, 6, 4, 3, 3, 2]);
  // the bound for each move of up to seven points
  for (let n = 2; n < 8; n++) for (const g of X.permutations(n)) {
    const m = n - X.rests(g), e = (n * (n - 1)) / 2;
    if (m) assert(X.pairCycles(X.cycles(g).map((c) => c.length)) <= e - (m * (n - 2)) / 4);
  }
  for (let n = 2; n <= 20; n++) {
    const q = n * 2 ** (-(n - 2) / 4), w = X.mistake(n, X.nets(n));
    assert(w >= 1 && w <= 1 + sum(upto(n - 1).map((i) => q ** (i + 2))));
  }
  const q = 50 * 2 ** -12;
  assert(q > 0.0115 && q < 0.0125);
  eq(Math.round(X.mistake(5, X.nets(5)) * 100), 398);
}
assert(1024 / X.factorial(10) < 1 / 3000 && X.factorial(20) > 2e18);

// the walk for four coins, with all chances exactly
{
  const G = X.permutations(4), rows = upto(16).map((x) => upto(4).map((i) => (x >> i) & 1)), code = (r) => r.reduce((a, v, i) => a | (v << i), 0);
  const step = rows.map((x) => {
    const to = Array(16).fill(0), ok = G.filter((g) => g.every((j, i) => x[j] === x[i]));
    for (const g of ok) {
      const left = rows.filter((y) => g.every((j, i) => y[j] === y[i]));
      for (const y of left) to[code(y)] += 1 / ok.length / left.length;
    }
    return to;
  });
  const size = [1, 4, 6, 4, 1], fair = rows.map((r) => 1 / 5 / size[sum(r)]), next = upto(16).map((y) => sum(fair.map((p, x) => p * step[x][y])));
  next.forEach((p, y) => assert(Math.abs(p - fair[y]) < 1e-12));
  let p = upto(16).map((x) => (x === 15 ? 1 : 0));
  for (let t = 1; t < 60; t++) {
    p = upto(16).map((y) => sum(p.map((v, x) => v * step[x][y])));
    for (let h = 0; h < 5; h++) assert(Math.abs(sum(rows.map((r, x) => (sum(r) === h ? p[x] : 0))) - 0.2) <= (23 / 24) ** t);
  }
  const a = [1, 1 / 2, 3 / 8, 5 / 16, 35 / 128];
  upto(5).forEach((h) => eq(sum(X.permutations(h).map((g) => 0.5 ** X.cycles(g).length)) / X.factorial(h), a[h]));
  eq(sum(a.map((v, h) => v * a[4 - h])), 1);
  let seed = 7;
  const chance = () => ((seed = (seed * 48271) % 2147483647), seed / 2147483647), tally = [0, 0, 0, 0, 0];
  let x = [1, 1, 1, 1];
  for (let i = 0; i < 50000; i++) {
    const r = X.round(x, chance);
    assert(r.move.every((j, i) => x[j] === x[i]) && r.move.every((j, i) => r.x[j] === r.x[i]));
    tally[sum((x = r.x))]++;
  }
  assert(tally.every((t) => Math.abs(t / 50000 - 0.2) < 0.02));
}

// the minus
for (const F of [...Object.values(X.FIGURES), { n: 6, moves: X.FACE_TURNS }, { n: 5, moves: X.permutations(5) }, { n: 5, moves: X.closure([[1, 2, 3, 4, 0], [0, 4, 3, 2, 1]]) }]) for (const k of [1, 2, 3]) {
  const all = X.colourings(F, k);
  eq(X.polynomial(F, k), all.length), eq((-1) ** F.n * X.polynomial(F, -k) + 0, all.filter((c) => !c.odd).length);
}
{
  const F = { n: 6, moves: X.FACE_TURNS }, left = X.colourings(F, 2).filter((c) => !c.odd);
  eq(left.map((c) => sum(c.x)), [3, 3]);
  eq(X.colourings(F, 2).filter((c) => sum(c.x) === 3).length, 2);
  eq(left.map(({ x }) => F.moves.filter((g) => g.every((j, i) => x[j] === x[i])).length).sort(), [2, 3]);
  for (const k of [1, 2, 3, -2]) eq(X.polynomial(F, k), (k ** 6 + 3 * k ** 4 + 12 * k ** 3 + 8 * k ** 2) / 24);
  eq([X.polynomial(X.FIGURES.four, 2), X.polynomial(X.FIGURES.four, -2)], [6, 4]);
}

// nobody stays
for (const G of [...Object.values(X.GROUPS), { n: 5, moves: X.permutations(5) }]) {
  const f = G.moves.map(X.rests), N = f.length;
  eq(sum(f) / N, 1), eq(sum(f.map((x) => x * x)) / N, X.kindsOfPairs(G));
  assert(f.filter((x) => !x).length * G.n >= N);
}
eq(X.GROUPS.line.moves.map(X.rests).filter((x) => !x).length * 5, 20);
assert(0.8 ** 21 < 0.0093 && 0.8 ** 21 > 0.009);

// the four problems
const tables = (n) => sum(X.permutations(n).map((g) => {
  const cells = upto(n * n), back = (k) => g[Math.floor(k / n)] * n + g[k % n];
  let c = 1;
  for (const cyc of X.cycles(cells.map(back))) c *= upto(n).filter((v) => cyc.reduce((w) => g[w], v) === v).length;
  return c;
})) / X.factorial(n);
eq([tables(2), tables(3)], [10, 3330]);
{
  const four = [[0, 1, 2, 3, 4, 5], [1, 0, 3, 2, 4, 5], [1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 5, 4]].map(X.rests);
  eq(four, [6, 2, 2, 2]);
  for (const g of X.permutations(3)) assert(X.rests(g) + (X.isOdd(g) ? 0 : 2) > 0);
  for (const n of [4, 5, 6, 7]) {
    const c = X.permutations(n).map((g) => X.cycles(g).length);
    eq(sum(c.map((x) => 2 ** x)) / c.length, n + 1);
  }
  assert(1001 / 2 ** 17 < 0.008);
}
console.log("orbit-counting: all right");
{
  // with reflections and the exchange there are fourteen kinds of patterns
  const all = Array.from({ length: 256 }, (_, x) => x), least = (x) => Math.min(...X.kindOf(x, "mirror"), ...X.kindOf(255 ^ x, "mirror"));
  assert.equal(new Set(all.map(least)).size, 14);
  // the quotient for five points, and the attempts with five places
  assert.equal((34 * 120) / 1024, 255 / 64);
  assert(0.8 ** 21 < 0.0093 && 0.8 ** 20 > 0.0115 && Math.exp(-4.61) < 0.01);
  const q = 50 * 2 ** -12;
  assert(Math.abs((q ** 2 - q ** 51) / (1 - q) - 0.00015) < 0.00001);
}
