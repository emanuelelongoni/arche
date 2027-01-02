// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, { upto } = X;
const all = (n, p = 2) => (n ? all(n - 1, p).flatMap((x) => upto(p).map((v) => [...x, v])) : [[]]);
const some = (l) => new Set(l.map(String));

// Which beginnings can still go on without a bell after a list? All turns of the table that the group allows.
const left = (n, moves, p = 2, turns = upto(n)) => {
  let S = all(n, p).filter((x) => !X.alike(x));
  for (const m of moves) {
    const T = new Map();
    for (const x of S) {
      const y = X.plus(x, m, p);
      if (!X.alike(y)) for (const i of turns) T.set(X.turned(y, i).join(), X.turned(y, i));
    }
    S = [...T.values()];
  }
  return S.length;
};
for (const n of [2, 4, 8]) eq([X.list(n).length, left(n, X.list(n))], [2 ** (n - 1) - 1, 0]);
eq([X.list(3, 3).length, left(3, X.list(3, 3), 3)], [8, 0]);
{
  const O = [1, 0, 1, 0], N = [1, 1, 0, 0], S = [1, 0, 0, 0], w = [0, 1, 2], u = [0, 0, 1];
  eq(left(4, [O, N, O, S, O, N, O]), 0);
  eq(left(3, [w, w, u, w, w, u, w, w], 3), 0);
  // classes of patterns to be won, one for each move if the table rests
  for (const n of [2, 4, 8]) eq((all(n).length - 2) / 2, X.list(n).length);
}
// no list with three, five, six: the sets of patterns that are still possible never become empty
for (const n of [3, 5, 6]) {
  const P = all(n), at = new Map(P.map((x, i) => [x.join(), i])), bits = (l) => l.reduce((a, i) => a | (1n << BigInt(i)), 0n);
  const turns = P.map((x) => bits(upto(n).map((i) => at.get(X.turned(x, i).join()))));
  const sum = P.map((m) => P.map((x) => at.get(X.plus(x, m).join()))), good = (i) => X.alike(P[i]);
  const start = bits(P.map((_, i) => i).filter((i) => !good(i))), seen = new Set([start]);
  for (const s of seen) for (const m of sum) {
    let t = 0n;
    P.forEach((_, i) => (s >> BigInt(i)) & 1n && !good(m[i]) && (t |= turns[m[i]]));
    assert(t !== 0n), seen.add(t);
  }
}
// dials with three positions on a table with two places: no list, though two is smaller than three
{
  const P = all(2, 3), start = P.filter((x) => !X.alike(x)), seen = new Map([[start.map(String).sort().join(";"), start]]);
  for (const S of seen.values()) for (const m of P) {
    const N = new Map();
    for (const x of S) {
      const y = X.plus(x, m, 3);
      if (!X.alike(y)) for (const i of [0, 1]) N.set(String(X.turned(y, i)), X.turned(y, i));
    }
    assert(N.size > 0), seen.set([...N.keys()].sort().join(";"), [...N.values()]);
  }
}
eq(X.D([0, 1, 2], 3), [2, 2, 2]);
// stairs
for (const n of [2, 4, 8]) {
  const depth = (x) => { let j = 0; while (x.some(Boolean)) (x = X.D(x)), j++; return j; };
  const at = Array(n + 1).fill(0);
  for (const x of all(n)) {
    const j = depth(x);
    at[j]++;
    for (const i of upto(n)) assert(depth(X.plus(x, X.turned(x, i))) < Math.max(j, 1));
  }
  eq(at.slice(1).map((_, j) => at.slice(0, j + 2).reduce((a, b) => a + b)), upto(n).map((j) => 2 ** (j + 1)));
}
for (const n of [3, 5, 6, 7, 9, 10, 11, 12]) for (const x of all(n)) {
  let y = x;
  for (let i = 0; i < 16; i++) y = X.D(y);
  eq(y.every((v) => v === 0), String(X.turned(x, X.full(n, 2))) === String(x));
}
// rings of whole numbers
for (const n of [2, 4, 8]) for (let t = 0; t < 300; t++) {
  let r = upto(n).map((i) => (7919 * (t + 1) * (i + 3) ** 2) % 1000), k = 0;
  while (r.some(Boolean)) {
    const before = Math.max(...r);
    (r = X.step(r)), k++;
    assert(Math.max(...r) <= before && (k !== n || r.every((v) => v % 2 === 0)));
  }
  assert(k <= 10 * n);
}
eq([[1, 1, 0], [0, 1, 1], [1, 0, 1]].map(X.step), [[0, 1, 1], [1, 0, 1], [1, 1, 0]]);

// brackets and seatings
const S8 = X.permutations(8), names = S8.map(X.bracket);
eq([S8.length, some(names).size], [40320, 315]);
{
  const same = S8.filter((g) => X.bracket(g) === X.bracket(upto(8))), groups = new Set();
  eq(same.length, 128);
  const one = new Map(S8.map((g, i) => [names[i], g]));
  for (const g of one.values()) groups.add(same.map((h) => X.after(g, X.after(h, X.inverse(g))).join("")).sort().join());
  eq(groups.size, 315);
  // every element whose order is a power of 2 keeps a bracket
  const kinds = new Map(S8.filter((g) => X.order(g) === X.full(X.order(g), 2)).map((g) => [X.cycles(g).map((c) => c.length).sort().join(), g]));
  for (const g of kinds.values()) assert([...one].some(([b, w]) => X.bracket(X.after(g, w)) === b));
}
{
  const seen = new Set();
  for (const g of X.permutations(9)) seen.add(X.seating(g));
    eq([seen.size, 4480 % 3, 315 % 2], [4480, 1, 1]);
  // a turn of the first table and a turn of the circle generate the 81 symmetries of the first seating
  const one = [1, 2, 0, 3, 4, 5, 6, 7, 8], round = [3, 4, 5, 6, 7, 8, 0, 1, 2], group = new Map([[String(upto(9)), upto(9)]]);
  for (const g of group.values()) for (const h of [one, round]) group.set(String(X.after(h, g)), X.after(h, g));
  eq(group.size, 81);
  const same = new Set();
  for (const g of X.permutations(9)) if ([one, round].every((h) => X.seating(X.after(h, g)) === X.seating(g))) same.add(X.seating(g));
  eq(same.size, 4);
}

// elements that belong to a prime
for (const [n, two, three, five] of [[3, 4, 3, 1], [4, 16, 9, 1], [5, 56, 21, 25], [6, 256, 81, 145], [7, 1072, 351, 505], [8, 11264, 1233, 1345]]) {
  const P = X.permutations(n);
  eq([2, 3, 5].map((p) => P.filter((g) => X.full(X.order(g), p) === X.order(g)).length), [two, three, five]);
  for (const [p, c] of [[2, two], [3, three], [5, five]]) eq(c % X.full(P.length, p), 0);
}
for (const g of [...X.permutations(6), upto(12).map((i) => (i + 1) % 12)]) {
  const r = X.order(g), ps = X.primes(r).map(([p]) => p), parts = ps.map((p) => X.part(g, p));
  for (const { g: u, q } of parts) eq(X.order(u), q);
  eq(parts.reduce((a, u) => X.after(u.g, a), upto(g.length)), g);
}
eq([2, 3].map((p) => X.part(upto(12).map((i) => (i + 1) % 12), p).s), [9, 4]);

// numbers
const marked = (p, to) => upto(to).map((i) => i + 1).filter((v) => v % p === 1 && X.made(v, p));
eq(marked(3, 31), [1, 4, 7, 13, 16, 19, 25, 28, 31]), eq(marked(5, 31).slice(0, 4), [1, 11, 16, 31]);
eq(marked(2, 40).length, 20);
{
  const maps = [1, 2, 4].flatMap((a) => upto(7).map((b) => upto(7).map((x) => (a * x + b) % 7)));
  eq(maps.filter((g) => X.order(g) === 3).length / 2, 7);
  const A5 = X.permutations(5).filter((g) => X.cycles(g).length % 2 === 1);
  eq([A5.length, ...[3, 5, 2].map((r) => A5.filter((g) => X.order(g) === r).length / (r === 2 ? 1 : r - 1))], [60, 10, 6, 15]);
}

// the square, the strange switches, the number of teams
{
  const S4 = X.permutations(4), c = [1, 2, 3, 0], x = [2, 3, 0, 1], y = [1, 0, 3, 2], g = [0, 2, 1, 3];
  const P = S4.filter((h) => upto(4).every((i) => [1, 3].includes(X.mod(h[(i + 1) % 4] - h[i], 4))));
  eq(P.length, 8), eq(X.after(g, X.after(x, X.inverse(g))), y);
  assert(P.some((h) => String(h) === String(y)) && P.every((h) => String(X.after(h, x)) === String(X.after(x, h))) && String(X.after(c, y)) !== String(X.after(y, c)));
}
{
  const G = X.permutations(3), one = upto(3), start = G.filter((g) => String(g) !== String(one)), seen = new Map([[start.map(String).sort().join(), start]]);
  for (const A of seen.values()) for (const x of G) for (const y of G) {
    const B = new Map();
    for (const d of A) for (const e of [d, X.inverse(d)]) for (const f of [X.after(x, X.after(e, X.inverse(y)))]) if (String(f) !== String(one)) for (const h of [f, X.inverse(f)]) B.set(String(h), h);
    eq([...B.values()].filter((d) => X.order(d) === 3).length, 2), assert([...B.values()].filter((d) => X.order(d) === 2).length >= 2);
    seen.set([...B.keys()].sort().join(), [...B.values()]);
  }
}
{
  let f = 1n;
  for (let i = 1n; i <= 13n; i++) f *= i;
  assert(f % 1024n === 0n && f % 2048n !== 0n);
  assert(49487367289 / 49910531351 > 0.99);
}
console.log("sylow: all right");
