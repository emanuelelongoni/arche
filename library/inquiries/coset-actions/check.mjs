// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, { upto } = X, sum = (l) => l.reduce((a, b) => a + b, 0), rests = (g) => g.filter((x, i) => x === i).length;
const shape = (g) => X.cycles(g).map((c) => c.length).sort().reverse().join("");
const S6 = X.permutations(6);

// teams and schedules
eq([X.DAYS.length, new Set(X.DAYS).size, X.SCHEDULES.length], [15, 15, 6]);
for (const s of X.SCHEDULES) {
  eq(new Set(s.flatMap((d) => d.split(" "))).size, 15);
  for (const t of X.SCHEDULES) if (s !== t) eq(s.filter((d) => t.includes(d)).length, 1);
}
{
  const pic = S6.map(X.onSchedules), turned = {};
  eq(new Set(pic.map(String)).size, 720);
  S6.forEach((g, i) => (turned[shape(g)] ??= new Set()).add(shape(pic[i])));
  const to = Object.fromEntries(Object.entries(turned).map(([k, v]) => [k, [...v].join()]));
  eq([to["21111"], to["3111"], to["411"], to["51"]], ["222", "33", "411", "51"]);
  eq(new Set(pic.map((p) => p[0])).size, 6);
}
{
  const names = (d) => d.split(" ").map((m) => `${+m[0] + 1}${+m[1] + 1}`).join(" ");
  const mine = ["01 23 45", "02 14 35", "03 15 24", "04 13 25", "05 12 34"].sort();
  assert(X.SCHEDULES.some((s) => s.join() === mine.join()));
  eq(mine.map(names).sort(), ["12 34 56", "13 25 46", "14 26 35", "15 24 36", "16 23 45"]);
}

// twelve cards
{
  const a = X.topStays(6), b = X.topSecond(6), A = X.couples(a), B = X.couples(b);
  eq(X.cycles(A), [[0], [1, 2, 4, 3, 5]]), eq(X.cycles(B), [[0, 1, 3, 4, 2, 5]]);
  for (const g of [a, b]) assert(g.every((x, i) => g[11 - i] === 11 - x));
  const days = (g) => X.KEPT.map((d) => X.KEPT.indexOf(X.moveDay(g, d)));
  eq(days(A), [1, 3, 4, 2, 0]), eq(days(B), [4, 3, 1, 2, 0]);
  const G = X.closure([A, B]);
  eq([G.length, new Set(G.map((g) => String(days(g)))).size, X.closure([a, b]).length, X.factorial(12) / 7680], [120, 120, 7680, 62370]);
  assert(G.every((g) => !days(g).includes(-1)) && X.SCHEDULES.some((s) => s.join() === [...X.KEPT].sort().join()));
  eq(G.filter((g) => g[0] === 0 && g[1] === 1).length, 4), eq(new Set(G.filter((g) => g[0] === 0 && g[1] === 1).map((g) => g[2])).size, 4);
  // the lines of the piece are the same five days all the time
  let pack = upto(12);
  for (let i = 0; i < 60; i++) {
    pack = X.shuffled(pack, i % 3 ? a : b);
    const who = upto(6).map((k) => Math.min(pack[k], 11 - pack[k]));
    eq(X.KEPT.map((d) => X.moveDay(who, d)).sort(), [...X.KEPT].sort());
  }
}

// only six: as many swaps as moves with k couples
for (let n = 5; n < 40; n++) for (let k = 2; 2 * k <= n; k++) {
  let left = 1n;
  for (let j = n - 2; j > n - 2 * k; j--) left *= BigInt(j);
  let right = 1n;
  for (let j = 1; j <= k; j++) right *= BigInt(j) * (j > 1 ? 2n : 1n);
  eq(left === right, n === 6 && k === 3);
}

// fair votes: by all situations for small numbers
const count = (n, k) => (k === 1 ? [[n]] : upto(n + 1).flatMap((x) => count(n - x, k - 1).map((r) => [x, ...r])));
for (const [m, most] of [[1, 6], [2, 9], [3, 7], [4, 3]]) {
  const P = X.permutations(m), at = new Map(P.map((p, i) => [p.join(), i])), act = P.map((g) => P.map((l) => at.get(X.after(g, l).join())));
  for (let n = 1; n <= most; n++) {
    const fair = count(n, P.length).every((s) => {
      const K = P.filter((_, i) => s.every((v, j) => s[act[i][j]] === v));
      return upto(m).some((x) => K.every((g) => g[x] === x));
    });
    eq(fair, !X.asSum(m, n), `${m} ${n}`);
  }
}
for (let m = 2; m < 7; m++) for (let n = 1; n < 13; n++) {
  const s = X.asSum(m, n);
  if (!s) continue;
  assert(sum(s) === m && s.every((d) => d > 1 && n % d === 0));
  const { z, lists } = X.undecided(s, n), all = (l) => l.map(String).sort().join("|");
  assert(lists.length === n && rests(z) === 0 && all(lists) === all(lists.map((l) => X.after(z, l))));
}
eq([X.asSum(5, 6), X.asSum(3, 5), X.asSum(3, 2)], [[3, 2], null, null]);

// the drums
{
  const pairs = (g) => X.cycles(g).filter((c) => c.length > 1).map((c) => c.map((x) => x + 1).join("")).join(" ");
  eq(X.DOORS.map((d) => d.map(pairs)), [["23 67", "13 57", "14 27"], ["13 57", "23 67", "16 34"]]);
  const key = (t) => [...t].sort().join(""), names = X.TRIPLES.map(key);
  for (const s of upto(3)) eq(X.TRIPLES.map((t) => names.indexOf(key(t.map((x) => X.DOORS[0][s][x])))), X.DOORS[1][s]);
  for (const t of X.TRIPLES) for (const u of X.TRIPLES) if (t !== u) eq(t.filter((x) => u.includes(x)).length, 1);
  const both = X.closure(upto(3).map((s) => [...X.DOORS[0][s], ...X.DOORS[1][s].map((x) => x + 7)]));
  eq(both.length, 168);
  for (const g of both) eq(rests(g.slice(0, 7)), rests(g.slice(7).map((x) => x - 7)));
  // no names make them equal
  assert(!X.permutations(7).some((f) => upto(3).every((s) => upto(7).every((i) => f[X.DOORS[0][s][i]] === X.DOORS[1][s][f[i]]))));
  eq(X.DOORS.map((d) => upto(7).filter((i) => d.every((g) => g[i] !== i))), [[6], [2]]);
}

// sizes
eq(Object.values(X.PACKS).map((p) => X.chain(p.gens).map((l) => Object.keys(l).length).reduce((a, b) => a * b, 1)), [120, 24, 7680, 95040]);
eq(X.chain(X.PACKS.turned.gens).map((l) => Object.keys(l).length).slice(0, 6), [12, 11, 10, 9, 8, 1]);
{
  const { gens } = X.PACKS.couples, G = new Set(X.closure(gens).map(String)), C = X.chain(gens);
  for (const g of S6) eq(X.sifted(C, g).place === null, G.has(String(g)));
  // the moves that leave the first thing alone are made of the brackets
  const t = {};
  for (const g of X.closure(gens)) t[g[0]] ??= g;
  const made = gens.flatMap((s) => Object.keys(t).map((p) => X.after(X.inverse(t[s[p]]), X.after(s, t[p]))));
  eq(X.closure(made).length, 20);
}

// the four problems
{
  let ways = 0;
  for (let d = 0; d <= 1; d++) for (let c = 0; 3 * c <= 6 - 6 * d; c++) for (let b = 0; 2 * b <= 6 - 6 * d - 3 * c; b++) ways++;
  eq(ways, 8);
}
console.log("coset-actions: all right");
