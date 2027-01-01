// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i);
const P = X.poly(X.Q), S = (f) => X.show(f);
let seed = 7;
const rnd = (n) => (seed = (seed * 48271) % 2147483647) % n;

// the four rules
X.rules.forEach((r, i) => {
  let v = r.start;
  for (let k = 1; k < 60; k++) {
    assert.equal(r.on(v), i !== 1 || k <= 5, `${i} ${k}`);
    assert(!/NaN|undefined/.test(X.orbitWords(i, k, v)));
    v = r.next(v);
  }
});
// conditions, look by look
{
  const n = X.cases.map((c) => X.looks(c).length - 1);
  assert.equal(X.looks({ p: P.make([]), f: P.make([[1, 1, 0]]), g: P.make([[1, 0, 1]]) }).length, 1);
  // the same point with another denominator
  assert(!X.rules[1].on([1n, 0n, 2n]) && X.rules[1].on([4n, 0n, 2n]) && X.rules[2].on([10n, 3n, 11n]) && !X.rules[2].on([1n, 1n, 2n]) && X.rules[2].on([2n, 2n, 2n]));
  assert.deepEqual(n, [3, 1, 4, 2], n.join());
  const y = P.make([[1, 0, 1]]), two = X.looks({ p: P.make([[1, 1, 0]]), f: P.make([[1, 1, 0], [1, 0, 2]]), g: y });
  assert.deepEqual(two.map(S), ["x", "y^{2} + x", "2y^{2} + x"]);
  // a square: x(x+1)(2x+1) = 2x³ + 3x² + x
  const sq = X.looks({ p: P.make([[6, 0, 1], [-2, 3, 0], [-3, 2, 0], [-1, 1, 0]]), f: P.make([[1, 1, 0], [1, 0, 0]]), g: P.make([[1, 0, 1], [1, 2, 0], [2, 1, 0], [1, 0, 0]]) });
  assert.equal(S(sq[0]), S(sq[1]));
  // the example with three free crossings, and the two rules settled by one look
  const three = P.corners([P.make([[1, 1, 1], [-1, 0, 0]]), P.make([[1, 0, 2], [-1, 1, 0]])]);
  assert.deepEqual(three.map(P.top).map(String).sort(), ["0,2", "1,1", "2,0"]);
  const fib = P.into(P.make([[1, 0, 2], [-1, 1, 1], [-1, 2, 0]]), P.make([[1, 0, 1]]), P.make([[1, 1, 0], [1, 0, 1]]));
  assert.equal(S(fib), "x^{2} + xy - y^{2}");
  // r factors need r + 1 looks
  for (let r = 1; r < 6; r++) {
    let g = P.make([[1, 0, 0]]);
    for (let k = 0; k < r; k++) g = P.times(g, P.make([[1, 1, 0], [-k, 0, 0]]));
    const l = X.looks({ p: P.add(P.make([[1, 0, 1]]), g, X.Q.of(-1)), f: P.make([[1, 1, 0], [1, 0, 0]]), g: P.make([[1, 0, 1]]) });
    assert.equal(l.length - 1, r + 1);
  }
}
// the game with crossings, and with a limit: the longest one by trying everything that matters
{
  assert.equal(X.left([[1, 1]]), Infinity);
  assert.equal(X.left([[3, 0], [0, 2]]), 6);
  assert.equal(X.left([[3, 0], [0, 2], [1, 1]]), 4);
  assert.equal(X.left([[0, 0]]), 0);
  const memo = new Map();
  const best = (cap, st) => {
    const key = `${cap}|${st.map(String).sort().join(";")}`;
    if (memo.has(key)) return memo.get(key);
    let b = 0;
    for (let x = 0; x <= cap; x++) {
      const y = Math.min(cap - x, ...st.filter((s) => s[0] <= x).map((s) => s[1] - 1));
      if (y >= 0) b = Math.max(b, 1 + best(cap + 1, [...st.filter((s) => !(s[0] >= x && s[1] >= y)), [x, y]]));
    }
    memo.set(key, b);
    return b;
  };
  for (const m of [0, 1, 2, 3, 4]) assert.equal(best(m, []), X.record(m));
  assert.deepEqual([1, 2, 3, 4].map(X.record), [4, 11, 26, 57]);
  // the way described in the text
  for (let m = 0; m < 9; m++) {
    const g = [[0, m]];
    for (let y = m - 1; y >= 0; y--) for (let x = m + g.length - y; x >= 0; x--) g.push([x, y]);
    assert.equal(g.length, X.record(m));
    if (m < 6) g.forEach((s, i) => assert(s[0] + s[1] <= m + i && !X.gone(g.slice(0, i), s)));
  }
  // space
  const space = (m) => {
    let k = 1;
    for (let j = m - 1; j >= 0; j--) k += X.record(m + k - j);
    return k;
  };
  assert.equal(space(1), 12);
  assert.equal(space(2), 65531);
  assert.equal(3 + 65531, 65534);
  // m = 3: 65531 moves, and then the last plane
  assert.equal(65531n + (2n ** 65536n - 65534n - 3n), 2n ** 65536n - 6n);
  assert(65000 * Math.log10(2) > 19000);
}
// hidden points: these sampled throws end with as many free crossings as points.
// (Not every choice of points does: with five points on one line infinitely many crossings stay free, see below.)
for (let r = 1; r <= 5; r++) for (let go = 0; go < 6; go++) {
  const pts = [];
  while (pts.length < r) {
    const p = [rnd(101), rnd(101)];
    if (!pts.some((q) => q.join() === p.join())) pts.push(p);
  }
  let G = [];
  for (let k = 0; k < 7; k++) {
    const f = X.throwDice(pts, rnd);
    assert(pts.every((p) => X.value(f, p) === 0));
    assert(X.D.top(f).reduce((s, t) => s + t) <= 4);
    G = X.D.corners([...G, f]);
    assert(X.left(G.map(X.D.top)) >= r);
  }
  assert.equal(X.left(G.map(X.D.top)), r);
}
{
  const pts = range(5).map((x) => [x, 0]);
  let G = [];
  for (let k = 0; k < 9; k++) {
    const f = X.throwDice(pts, rnd);
    assert([...f.keys()].every((t) => t.split(",")[1] !== "0"));
    G = X.D.corners([...G, f]);
  }
  assert.equal(X.left(G.map(X.D.top)), Infinity);
}
// times
for (const p of [2, 3, 5]) for (let n = 0; n < 130; n++) {
  let m = n;
  while (m && m % p === 0) m /= p;
  assert.equal(X.holds(n, p), m === 1);
}
// words: none contains an earlier one
const w = (k) => `x${"y".repeat(k)}x`;
for (let i = 0; i < 12; i++) for (let j = 0; j < i; j++) assert(!w(i).includes(w(j)));
// the drawn curve
{
  const zero = new Set();
  for (let at = 0, n = 1; n < 12; n++) {
    for (let k = 0; k < n; k++) zero.add(at + k);
    at += n + 1;
  }
  assert.deepEqual([...zero].slice(0, 10), [0, 2, 3, 5, 6, 7, 9, 10, 11, 12]);
  assert.deepEqual(range(14).filter((n) => !zero.has(n)), [1, 4, 8, 13]);
}
// back from the accident, against the ways forwards from 64 beginnings, at most 5000 mixtures for each
for (const { all, start } of X.vessels) {
  let S = start, n = 0;
  for (let T; (T = X.back(all, S)).join() !== S.join(); n++) S = T;
  console.log(n, S.join(" "));
  const bad = (s) => start.some((t) => s[0] >= t[0] && s[1] >= t[1]);
  for (let a = 0; a < 8; a++) for (let b = 0; b < 8; b++) {
    const seen = new Set([`${a},${b}`]), wait = [[a, b]];
    let hit = false;
    while (wait.length && !hit) {
      const s = wait.shift();
      hit = bad(s);
      for (const [u, v] of all) if (s[0] >= u[0] && s[1] >= u[1]) {
        const t = [s[0] - u[0] + v[0], s[1] - u[1] + v[1]];
        if (!seen.has(t.join()) && seen.size < 5000) seen.add(t.join()), wait.push(t);
      }
    }
    assert.equal(hit, X.gone(S, [a, b]), `${a},${b}`);
  }
}
// a run without end from one B, with at most four A
for (let a = 0, b = 1, k = 0; k < 200; k++) {
  [a, b] = [a + 3, b - 1];
  assert(a <= 4 && b >= 0);
  [a, b] = [a % 2, b + (a >> 1)];
  assert(b >= 1 && b >= k / 2);
}
// the pieces of the two equations, on whole numbers
for (let x = -9; x < 10; x++) for (let y = -9; y < 10; y++)
  assert.equal(y * (x - 3) === 0 && y * (x * x + y * y - 25) === 0, y === 0 || (x === 3 && Math.abs(y) === 4));
assert.equal(X.timesWords(2, 20), "Up to time $20$ the condition held at $1$, $2$, $4$, $8$, $16$.");
console.log("ok");
