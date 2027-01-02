// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const rows = (n, top) => (n === 0 ? [[]] : rows(n - 1, top).flatMap((r) => Array.from({ length: top + 1 }, (_, x) => [...r, x])));

// which rows can be juggled, and the number of balls
assert(!X.works([5, 4, 3]) && X.works([5, 3, 4]) && X.works([3, 4, 5]) && X.works([4, 4, 1]));
for (const a of rows(3, 8)) {
  const lands = new Set();
  let good = true;
  for (let t = 0; t < 60; t++) { const s = t + a[t % 3]; if (lands.has(s)) good = false; lands.add(s); }
  assert.equal(X.works(a), good);
  if (good) {
    let fly = 0; // balls in the air between the beats 30 and 31
    for (let t = 0; t <= 30; t++) if (t + a[t % 3] > 30) fly++;
    assert.equal(fly, X.balls(a));
  }
  if ((a[0] + a[1] + a[2]) % 3 === 0) { const [x, y, z] = a; assert([[x, y, z], [x, z, y]].some(X.works)); }
}
// Hall for small periods
for (const n of [2, 4, 5]) for (const a of rows(n, n - 1)) if (a.reduce((s, x) => s + x, 0) % n === 0) {
  const all = (r) => (r.length < 2 ? [r] : r.flatMap((x, i) => all(r.filter((_, j) => j !== i)).map((q) => [x, ...q])));
  if (n < 5 || a.every((x, i) => i === 0 || a[i - 1] <= x)) assert(all(a).some(X.works));
}
// cards: as many tricks as rows of cards, both ways
for (const n of [1, 2, 3, 4]) for (const b of [1, 2, 3]) {
  const tricks = rows(n, b).map(X.trick);
  assert.equal(new Set(tricks.map(String)).size, (b + 1) ** n);
  rows(n, b).forEach((c, i) => {
    assert(X.works(tricks[i])), assert.equal(X.balls(tricks[i]), Math.max(...c)), assert.deepEqual(X.cardsOf(tricks[i]), c);
  });
  if (n * b <= 9) assert.equal(rows(n, n * b).filter((a) => X.works(a) && X.balls(a) <= b).length, (b + 1) ** n);
}
// two tricks one after the other, and the exchange
const some = rows(3, 6).filter(X.works);
for (let i = 0; i < 300; i++) {
  const f = some[(i * 37) % some.length], g = some[(i * 101) % some.length], h = X.then_(g, f);
  assert(X.works(h)), assert.equal(X.balls(h), X.balls(f) + X.balls(g));
}
for (const start of [...some, [7, 5, 3, 1, 4], [8, 4, 0, 4], [6, 1, 5], [5, 7, 1, 3]]) {
  assert(X.works(start));
  let a = start, square = (r) => r.reduce((s, x) => s + x * x, 0);
  for (let i; (i = a.findIndex((x, k) => x >= a[(k + 1) % a.length] + 2)) >= 0; ) { const b = X.swap(a, i); assert(X.works(b) && b.every((x) => x >= 0) && square(b) < square(a)); a = b; }
  assert(a.every((x) => x === X.balls(start)));
}
// the packet
for (const r of [1, 2, 3]) {
  const key = (p) => p.map((c) => c.name * (c.up ? -1 : 1)).join(), start = X.packet(2 * r), seen = new Map([[key(start), start]]), list = [start];
  for (const p of list) for (const q of [X.cut(p, 1), X.turn(p, 2)]) if (!seen.has(key(q))) seen.set(key(q), q), list.push(q);
  assert.equal(list.length, 2 * [1, 1, 2, 6, 24, 120, 720][2 * r]);
  for (const p of list) { const up = X.second(p).filter((c) => c.up).map((c) => c.name % 2); assert(up.length === r && new Set(up).size === 1); }
}
// a single ring
for (let m = 1; m <= 48; m++) for (let a = 0; a < m; a++) for (let c = 0; c < m; c++) {
  const { rings, next } = X.rings(a, c, m), perm = new Set(next).size === m;
  assert.equal(perm && rings.length === 1, X.single(a, c, m), `${a} ${c} ${m}`);
  if (perm) assert.equal(next.some((y, x) => x === y), c % X.gcd(a - 1, m) === 0 || (a === 1 && c === 0) || m === 1);
}
// the lamplighter: the number against a search of all ways
{
  const start = "|0", far = new Map([[start, 0]]), list = [start];
  for (const s of list) {
    const d = far.get(s), [l, p] = s.split("|"), lit = l ? l.split(",").map(Number) : [], n = Number(p);
    assert.equal(X.home(lit, n), d, s);
    if (d >= 13) continue;
    const other = lit.includes(n) ? lit.filter((x) => x !== n) : [...lit, n].sort((a, b) => a - b);
    for (const t of [`${l}|${n + 1}`, `${l}|${n - 1}`, `${other}|${n}`]) if (!far.has(t)) far.set(t, d + 1), list.push(t);
  }
  for (const r of [1, 2]) {
    const all = Array.from({ length: 2 * r + 1 }, (_, i) => i - r), goal = X.home(all, 0);
    let now = new Map([[`${all}|0`, [all, 0]]]);
    for (let k = 0; k <= r; k++) {
      const top = Math.max(...[...now.values()].map(([l, n]) => X.home(l, n)));
      assert(top <= goal);
      const next = new Map();
      for (const [l, n] of now.values()) for (const [q, m] of [[l, n + 1], [l, n - 1], [l.includes(n) ? l.filter((x) => x !== n) : [...l, n].sort((a, b) => a - b), n]]) next.set(`${q}|${m}`, [q, m]);
      now = next;
    }
    assert.equal(goal, 6 * r + 1);
  }
}
// clocks: a rule exists exactly if d and m/d have no common divisor
for (let m = 1; m < 60; m++) for (let d = 1; d <= m; d++) if (m % d === 0) assert.equal(new Set(Array.from({ length: d }, (_, x) => ((x * m) / d) % d)).size === d, X.gcd(d, m / d) === 1);
