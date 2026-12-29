// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => Array.from({ length: n }, (_, i) => i);

// rounded shares
{
  const M = 400; // the parts behind the point on a fine grid without ties
  let good = 0;
  for (let i = 0; i < M; i++) for (let j = 0; j < M; j++) {
    const s = 30 + (i + 0.25) / M, t = 30 + (j + 0.5) / M, sum = Math.round(s) + Math.round(t) + Math.round(100 - s - t);
    assert([99, 100, 101].includes(sum)), (good += sum === 100);
  }
  assert(Math.abs(good / M ** 2 - 0.75) < 0.005);
  eq([374, 314, 312].map(X.rounded), [37, 31, 31]);
}
eq([142 + 153, 149 + 158], [295, 307]);

// the tables
for (const [kind, lots, colours] of [["exchange", 3, 2], ["rounds", 2, 1], ["half", 4, 1], ["flip", 4, 2], ["turns", 2, 1]]) {
  const T = X.table(X.DIVISIONS[kind]);
  eq([T.L.length, Math.max(...T.colours.flat())], [lots, colours]);
  for (const col of upto(lots)) eq(new Set(T.colours.map((r) => r[col])).size, 1); // the number of colours does not depend on x
}
eq(X.table(X.DIVISIONS.exchange).colours[0], [1, 2, 2]);

// the hat
eq(X.HAT.length, 18);
eq(X.colours(X.HAT, 1), [6, 6, 6]), eq(X.colours(X.HAT, -1), [6, 6, 6]);
eq(X.border(X.HAT), "aaaababbAAbAABAABBaB");
eq(X.short(X.border(X.HAT)).map(([l, e]) => (e === 1 ? l : l.toUpperCase())).join(""), "abaBabaBabaB");
eq(X.cover(X.HAT), null);
{
  const layer = {}, bar = (i, j, up, s) => upto(3).forEach((k) => { const c = up ? `${i},${j + k}` : `${i + k},${j}`; layer[c] = (layer[c] ?? 0) + s; });
  for (const j of [1, 2]) bar(0, j, 0, 1), bar(3, j, 0, 1);
  bar(1, 0, 0, 1), bar(2, 0, 0, 1);
  for (const i of [2, 3]) bar(i, 1, 1, 1), bar(i, 0, 1, -1);
  eq(Object.keys(layer).filter((c) => layer[c]).sort(), [...X.HAT].sort());
  assert(Object.values(layer).every((n) => n === 0 || n === 1));
}
{
  const six = ["0,3", "1,0", "1,1", "1,2", "1,3", "2,0"];
  eq(X.border(six), "aabAbbbAABaBBB"), eq(X.short(X.border(six)), []), eq(X.cover(six), null);
}
// every floor with 3, 6 or 9 squares that can be covered has a border that vanishes
{
  let floors = new Set(["0,0"]), seen = 0, left = 0;
  const norm = (c) => {
    const p = c.map((s) => s.split(",").map(Number)), x = Math.min(...p.map((q) => q[0])), y = Math.min(...p.map((q) => q[1]));
    return p.map(([i, j]) => `${i - x},${j - y}`).sort().join(" ");
  };
  for (let n = 2; n <= 9; n++) {
    const next = new Set();
    for (const f of floors) {
      const c = f.split(" ");
      for (const s of c) for (const [dx, dy] of Object.values(X.STEP)) {
        const [i, j] = s.split(",").map(Number), q = `${i + dx},${j + dy}`;
        if (!c.includes(q)) next.add(norm([...c, q]));
      }
    }
    floors = next;
    if (n % 3 === 0) for (const f of floors) {
      const c = f.split(" "), w = X.border(c);
      if (w && X.cover(c)) seen++, eq(X.short(w), []), eq(X.colours(c, 1), [n / 3, n / 3, n / 3]);
      else if (w && X.short(w).length === 0) left++;
    }
  }
  assert(seen > 300 && left > 0);
}
// the two moves for a word that is left
for (let n = 1; n <= 8; n++) for (const begin of [0, 1]) for (let m = 0; m < 2 ** n; m++) {
  const go = [{}, {}], word = upto(n).map((i) => [(i + begin) % 2, (m >> i) & 1]);
  word.forEach(([l, minus], i) => {
    const c = [i, i + 1, `e${i}`];
    c.forEach((p, k) => { const q = c[(k + 1) % 3]; if (minus) assert(!(q in go[l])), (go[l][q] = p); else assert(!(p in go[l])), (go[l][p] = q); });
  });
  const move = (l, p) => (p in go[l] ? go[l][p] : p);
  for (const l of [0, 1]) for (const p of Object.keys(go[l])) eq(String(move(l, move(l, move(l, p)))), p);
  let p = 0;
  for (const [l, minus] of word) p = minus ? move(l, move(l, p)) : move(l, p);
  eq(p, n);
}

// ends and areas
const any = (n) => Array.from({ length: n }, () => "abAB"[Math.floor(4 * Math.random())]).join("");
for (let k = 0; k < 500; k++) {
  const u = any(12), v = any(9);
  eq(X.triple(u + v), X.together(X.triple(u), X.triple(v)));
  const [x, y, A] = X.triple(u), back = [...u].reverse().map((l) => (l === l.toLowerCase() ? l.toUpperCase() : l.toLowerCase())).join("");
  eq(X.triple(back).map((t) => t + 0), [-x, -y, x * y - A].map((t) => t + 0));
  const closed = u + (x > 0 ? "A" : "a").repeat(Math.abs(x)) + (y > 0 ? "B" : "b").repeat(Math.abs(y)), [cx, cy, area] = X.triple(closed);
  eq([cx, cy], [0, 0]), assert(Math.abs(area) <= closed.length ** 2 / 16);
  let sum = 0; // squares counted as often as the walk goes round them
  for (let i = -30; i < 30; i++) for (let j = -30; j < 30; j++) sum += X.round(closed, i, j);
  eq(sum, area);
}
eq(X.triple("abAB"), [0, 0, 1]), eq(X.triple("a".repeat(10) + "b".repeat(10) + "A".repeat(10) + "B".repeat(10)), [0, 0, 100]);
for (let m = 1; m <= 300; m++) {
  const s = Math.ceil(Math.sqrt(m)), rows = Math.floor(m / s), rest = m % s;
  const w = "a".repeat(s) + "b".repeat(rows) + (rest ? "A".repeat(s - rest) + "b" + "A".repeat(rest) : "A".repeat(s)) + "B".repeat(rows + (rest ? 1 : 0));
  eq(X.triple(w), [0, 0, m]), assert(w.length <= 4 * s && w.length >= 4 * Math.sqrt(m) - 1e-9);
}

// games
eq(upto(6).map((n) => X.worth(["p", n + 1])), [1, 2, 3, 1, 4, 3]);
for (const g of X.GAMES) for (const h of X.GAMES) {
  eq(X.won([g, h]), X.worth(g) !== X.worth(h));
  for (const k of X.GAMES.slice(0, 7)) eq(X.won([g, h, k]), (X.worth(g) ^ X.worth(h) ^ X.worth(k)) !== 0);
}
eq([1 ^ 2, 1 ^ 3, 2 ^ 3, 1 ^ 4], [3, 2, 1, 5]), eq(X.won([["p", 3], ["p", 4], ["p", 5]]), true);
{
  const g = [];
  for (let n = 0; n <= 9; n++) g[n] = X.mex(new Set(upto(n).filter((i) => i && 2 * i < n).map((i) => g[i] ^ g[n - i])));
  eq(g.slice(1), [0, 0, 1, 0, 2, 1, 0, 2, 1]);
}
for (let k = 0; k <= 5; k++) for (const s of [0, Math.SQRT2]) assert(X.fractions(1.23456789 - s, 1.23456789 - s + 10 ** -k, 24).length >= 24);

// the closing problems
for (let n = 2; n <= 6; n++) for (let p = 1; p <= 9; p++) for (let q = 1; q <= 9; q++) {
  const w = "a".repeat(p) + "b".repeat(q) + "A".repeat(p) + "B".repeat(q);
  eq(X.short(w, n).length === 0, p % n === 0 || q % n === 0);
}
{
  const T = upto(27).map((i) => [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)]), mul = (s, t) => X.together(s, t).map((x) => x % 3);
  for (const t of T) eq(mul(t, mul(t, t)), [0, 0, 0]);
  for (const r of T) for (const s of T) for (const t of T) eq(mul(r, mul(s, t)), mul(mul(r, s), t));
  eq([mul([1, 0, 0], [0, 1, 0]), mul([0, 1, 0], [1, 0, 0])], [[1, 1, 1], [1, 1, 0]]);
}
for (const [gens, n] of [[["1230", "3210"], 1], [["120", "102"], 0], [["1230", "1023"], 0]]) {
  const G = X.generated(gens);
  eq(G.filter((k) => k !== G[0] && G.every((g) => X.after(g, k) === X.after(k, g))).length, n);
}
// ties when rounding: the border s + t = -1/2 is right, and s + t = 1/2 is wrong
eq([[100, 105, 795], [101, 104, 795]].map((v) => v.reduce((n, t) => n + X.rounded(t), 0)), [101, 100]);
// the squares with their numbers add up to A for every walk, closed or not
for (let k = 0; k < 300; k++) {
  const w = any(14);
  let sum = 0;
  for (let i = -16; i < 16; i++) for (let j = -16; j < 16; j++) sum += X.around(w, i, j);
  assert(sum === X.triple(w)[2]);
}
eq(X.around("abAB".repeat(10), 0, 0), 10), eq(X.short("abAB", 1), []);
// a division of the clock with six hours whose lot of 0 is good and which does not fit
{
  const lot = [0, 1, 1, 0, 2, 2];
  assert(lot[0] === lot[3] && lot[1] !== lot[4]);
}
// even and odd shifts: which moves come back, and what they make
{
  const V = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], mul = ([v, g], [w, h]) => [v.map((x, i) => x + g[i] * w[i]), g.map((x, i) => x * h[i])];
  const one = ([v, g]) => v.every((x) => x === 0) && g.every((x) => x === 1), R = [-2, -1, 0, 1, 2];
  const all = R.flatMap((a) => R.flatMap((b) => R.map((c) => [a, b, c]))).filter((v) => v.every((x) => (x - v[0]) % 2 === 0)).flatMap((v) => V.map((g) => [v, g]));
  const back = all.filter((m) => one(m) || one(mul(m, m)) || one(mul(m, mul(m, m))) || one(mul(mul(m, m), mul(m, m))));
  assert(back.length > 1 && back.every(([v]) => v.every((x) => x % 2 === 0)));
  for (const i of upto(3)) {
    const e = [0, 0, 0].map((_, j) => (j === i ? 2 : 0)), g = V.find((h) => h[i] === -1), p = [e, g], q = [[0, 0, 0], g];
    assert(one(mul(p, p)) && one(mul(q, q))), eq(mul(p, q)[0], e);
  }
}
