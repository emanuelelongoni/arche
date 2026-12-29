// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => Array.from({ length: n }, (_, i) => i);

// numbers of values
eq(X.EXPRESSIONS.map(([, p]) => X.values(p).length), [3, 4, 6, 1, 8, 12, 6, 24, 2]);
for (const [, p] of X.EXPRESSIONS) assert(new Set(X.values(p).map(([, k]) => k)).size === 1);
eq([1 * 2 + 3 * 4, 1 * 3 + 2 * 4, 1 * 4 + 2 * 3], [14, 11, 10]);
{
  const s = Math.sqrt((3 + Math.sqrt(5)) / 2), t = 1 / s;
  for (const x of [s, -s, t, -t]) assert(Math.abs(x ** 4 - 3 * x ** 2 + 1) < 1e-12);
  const v = [s * -s + t * -t, s * t + s * t, -2 * s * t];
  assert(Math.abs(v[0] + 3) < 1e-12 && Math.abs(v[1] - 2) < 1e-12 && Math.abs(v[2] + 2) < 1e-12);
}
// five letters: subgroups made by two moves have no index 3 or 4, and one has index 6
{
  const G = X.moves(5), key = (p) => p.join(""), after = (p, q) => q.map((i) => p[i]), found = new Set();
  for (let i = 0; i < 1500; i++) {
    const gens = [G[(i * 7919) % 120], G[(i * 104729 + 31) % 120]], seen = new Set(["01234"]), list = [[0, 1, 2, 3, 4]];
    for (const p of list) for (const g of gens) if (!seen.has(key(after(g, p)))) seen.add(key(after(g, p))), list.push(after(g, p));
    found.add(120 / list.length);
  }
  assert(!found.has(3) && !found.has(4) && found.has(5) && found.has(6) && found.has(2));
  eq(new Set(G.map(X.couple)).size, 6);
  const six = [...new Set(G.map(X.couple))];
  // different moves of the letters move the six couples in different ways
  const act = (g) => six.map((c) => six.indexOf(c.split(" | ").map((s) => s.split(" ").map((e) => [...e].map((x) => g[x]).sort().join("")).sort().join(" ")).sort().join(" | "))).join();
  eq(new Set(G.map(act)).size, 120);
}
eq(X.values(X.differences(5), 5).length, 2);

// houses
eq([1, 2, 3, 4].map(X.houses), [1, 3, 13, 71]), eq(X.subgroups(5), [1, 3, 13, 71, 461]);
for (const [n, s] of X.subgroups(6).entries()) assert(s <= (n + 1) * X.factorial(n + 1));

// the rounds of a house: n + 1 of them, each leads home, and they generate all short ways home
for (const n of [1, 2, 3, 4]) for (const a of X.moves(n)) for (const b of X.moves(n)) {
  if (X.reach(a, b).length < n) continue;
  const h = X.rounds(a, b);
  eq([h.green.length, h.rounds.length], [n - 1, n + 1]);
  for (const r of h.rounds) eq(X.walk(r.word, a, b).at(-1), 0);
  eq(new Set(h.rounds.map((r) => r.word)).size, n + 1);
}
eq(X.rounds([1, 0], [1, 0]).rounds.map((r) => r.word).sort(), ["Ab", "aa", "ba"]);

// rows
const systems = (rows) => X.judge(rows);
// the short test of the rows against going through all numbers
for (let t = 0; t < 3000; t++) {
  const rows = X.upto(1 + (t % 6)).map(() => { const m = 2 + Math.floor(Math.random() * 7); return [m, Math.floor(Math.random() * m)]; });
  const j = X.judge(rows), c = X.upto(j.N).map((x) => X.taken(rows, x));
  eq([j.free, j.twice, j.share], [c.includes(0), c.some((n) => n > 1), c.reduce((a, b) => a + b, 0)]);
}
eq(systems([[2, 0], [3, 0], [4, 1], [8, 3], [12, 7], [24, 23]]).free, false);
{
  // all exact systems with steps up to 12 and at most five rows: the largest step occurs twice
  let count = 0;
  const go = (rows) => {
    const N = X.common(rows);
    let x = 0;
    while (x < N && X.taken(rows, x)) x++;
    if (x === N) {
      count++;
      const m = rows.map(([s]) => s), top = Math.max(...m);
      if (rows.length > 1) assert(m.filter((s) => s === top).length >= 2);
      assert(Math.abs(m.reduce((s, k) => s + 1 / k, 0) - 1) < 1e-12);
      return;
    }
    if (rows.length === 5) return;
    for (let m = 2; m <= 12; m++) if (rows.every(([k, a]) => X.left(x - a, X.gcd(k, m)) !== 0)) go([...rows, [m, x % m]]);
  };
  go([]);
  assert(count >= 20, `${count}`);
}
// the looks of a subgroup do not fill the moves of four things
{
  const G = X.moves(4), after = (p, q) => q.map((i) => p[i]), back = (p) => p.reduce((q, j, i) => ((q[j] = i), q), []);
  for (const a of G) for (const b of G) {
    const seen = new Set(["0123"]), list = [[0, 1, 2, 3]];
    for (const p of list) for (const g of [a, b]) if (!seen.has(after(g, p).join(""))) seen.add(after(g, p).join("")), list.push(after(g, p));
    if (list.length === 24) continue;
    const all = new Set(G.flatMap((g) => list.map((h) => after(after(g, h), back(g)).join(""))));
    assert(all.size < 24);
  }
}

// cells
for (let k = 0; k < 400; k++) {
  const r = () => Math.floor(11 * Math.random()) - 5, v = [r(), r()], w = [r(), r()], N = X.area(v, w);
  if (!N) continue;
  eq(X.lots(v, w).length, N);
  const D = v[0] * w[1] - v[1] * w[0];
  let inside = 0;
  for (let x = -10; x <= 10; x++) for (let y = -10; y <= 10; y++) {
    const s = (x * w[1] - y * w[0]) / D, t = (v[0] * y - v[1] * x) / D;
    inside += s >= 0 && s < 1 && t >= 0 && t < 1;
    eq(X.lot(v, w, [x, y]) === "0,0", Number.isInteger(s) && Number.isInteger(t));
  }
  eq(inside, N);
}
const jumps = (a, b) => [[a, b], [b, a]].flatMap(([x, y]) => [[x, y], [x, -y], [-x, y], [-x, -y]]);
eq([[1, 2], [1, 3], [2, 3]].map(([a, b]) => X.generates(jumps(a, b))), [1, 2, 1]);
// subgroups of the plane, counted as pairs of moves that can change places
for (const [n, s] of [[1, 1], [2, 3], [3, 4], [4, 7]]) {
  const out = new Set();
  for (const a of X.moves(n)) for (const b of X.moves(n)) if (upto(n).every((i) => a[b[i]] === b[a[i]]) && X.reach(a, b).length === n) out.add(X.plan(a, b));
  eq(out.size, s), eq(upto(n + 1).filter((d) => d && n % d === 0).reduce((t, d) => t + d, 0), s);
}
eq([5, 6].map((n) => upto(n + 1).filter((d) => d && n % d === 0).reduce((t, d) => t + d, 0)), [6, 12]);

// the three values for degree four, from the coefficients
for (let k = 0; k < 100; k++) {
  const [x, y, z, w] = upto(4).map(() => Math.floor(Math.random() * 19) - 9), e = [x + y + z + w, x * y + x * z + x * w + y * z + y * w + z * w, x * y * z + x * y * w + x * z * w + y * z * w, x * y * z * w];
  const [r, s, t] = [x * y + z * w, x * z + y * w, x * w + y * z];
  assert(r + s + t === e[1] && r * s + r * t + s * t === e[0] * e[2] - 4 * e[3] && r * s * t === e[0] ** 2 * e[3] + e[2] ** 2 - 4 * e[1] * e[3]);
}
// each prime of the piece has at least two pairs of points to show
for (const p of [7, 11, 23, 41, 71, 79, 103, 127, 173]) assert(X.pairs(p).length > 1);

// four squares
const prime = (n) => n > 1 && upto(n).every((d) => d < 2 || n % d);
const kinds = new Set();
for (const p of upto(200).filter((n) => n > 3 && prime(n))) {
  const [a, b] = X.seed(p), all = X.pairs(p);
  assert(all.length);
  for (const f of all) {
    const k = X.sum(f.d) / p;
    assert((f.s + 1) ** 4 > p * p && X.inside(f.d, [a, b], p) && [1, 2, 3].includes(k));
    kinds.add(k);
    const r = X.repair(f.d, p);
    assert(r.every(Number.isInteger)), eq(X.sum(r), p);
  }
}
assert(kinds.has(1) && kinds.size === 3);
for (const p of [5, 7, 11, 13, 23]) for (const k of [2, 3]) {
  const top = Math.ceil(Math.sqrt(3 * p)) + 1;
  for (const x of upto(top)) for (const y of upto(top)) for (const z of upto(top)) for (const w of upto(top)) if (X.sum([x, y, z, w]) === k * p) {
    const r = X.repair([x, -y, z, -w], p);
    assert(r.every(Number.isInteger)), eq(X.sum(r), p);
  }
}
for (let k = 0; k < 200; k++) {
  const [x, y, z, w] = upto(4).map(() => Math.floor(Math.random() * 99) - 49);
  eq(3 * X.sum([x, y, z, w]), X.sum([x + y + z, w + x - y, w + y - z, w + z - x]));
}
eq([4 + 1 + 1 + 1, 9 + 4 + 1 + 1, 9 + 9 + 4 + 1], [7, 15, 23]);
for (const n of [7, 15, 23]) for (const x of upto(5)) for (const y of upto(5)) for (const z of upto(5)) assert(x * x + y * y + z * z !== n);

// the closing problems
{
  const e = (...pairs) => pairs.map((t) => [1, upto(6).map((i) => +t.includes(i + 1))]);
  eq([e([1, 2, 3], [4, 5, 6]), e([1, 2], [3, 4], [5, 6]), e([1, 2], [2, 3], [3, 1]), e([1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 1])].map((p) => X.values(p, 6).length), [10, 15, 20, 60]);
}
for (let n = 1; n <= 40; n++) for (let d = 1; d <= n; d++) if (n % d === 0) for (let k = 0; k < d; k++) {
  const s = Math.floor(Math.sqrt(n)), v = [d, 0], w = [k, n / d];
  let ok = false;
  for (let x = -s; x <= s; x++) for (let y = -s; y <= s; y++) ok ||= (x || y) && X.lot(v, w, [x, y]) === "0,0";
  assert(ok);
}
