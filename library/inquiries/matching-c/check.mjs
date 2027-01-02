// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = (a, b) => assert.deepEqual(a, b);

// a matching is one, and an obstacle is one
const right = (lists, mate) => {
  const used = mate.filter((b) => b >= 0);
  assert.equal(new Set(used).size, used.length);
  mate.forEach((b, a) => b < 0 || assert(lists[a].includes(b)));
};
const knows = (lists, group) => new Set(group.flatMap((a) => lists[a])).size;
const subsets = (n) => Array.from({ length: 2 ** n }, (_, s) => Array.from({ length: n }, (_, i) => i).filter((i) => (s >> i) & 1));
for (let k = 0; k < 300; k++) {
  const n = 1 + (k % 6), lists = Array.from({ length: n }, () => Array.from({ length: n }, (_, i) => i).filter(() => Math.random() < 0.45));
  const { mate, size, obstacle } = X.match(lists);
  right(lists, mate);
  const hall = subsets(n).every((s) => knows(lists, s) >= s.length);
  assert.equal(size === n, hall);
  if (!hall) assert.equal(knows(lists, obstacle), obstacle.length - 1);
  assert.equal(size, n - Math.max(...subsets(n).map((s) => s.length - knows(lists, s))));
  const l = X.lines(lists, mate);
  assert.equal(l.rows.length + l.cols.length, size);
  lists.forEach((g, r) => g.forEach((c) => assert(l.rows.includes(r) || l.cols.includes(c))));
  // the determinant with random numbers never says yes wrongly
  const d = X.det(lists.map((g) => Array.from({ length: n }, (_, c) => (g.includes(c) ? 1 + Math.floor(Math.random() * 100) : 0))), 101);
  if (d) assert(hall);
}

// the boards
const of = (h) => {
  const b = X.board(8, 8, h);
  return [b, X.match(b.lists)];
};
{
  const [b, m] = of(X.boards.corners);
  same([b.left.length, b.right.length, m.size], [30, 32, 30]);
}
{
  const [b, m] = of(X.boards.six);
  same([b.left.length, b.right.length, m.size], [29, 29, 28]);
  same(m.obstacle.map((i) => b.left[i].join()), ["0,0", "0,2", "1,1"]);
  assert(b.lists.every((l) => l.length));
}
{
  const [b, m] = of(X.boards.eight);
  same([b.left.length, b.right.length, m.size, m.obstacle.length, knows(b.lists, m.obstacle)], [28, 28, 27, 9, 8]);
  const g = X.boardGraph(8, 8, X.boards.eight), burnt = X.boards.eight.map(([r, c]) => 8 * r + c);
  assert(g.every((l, v) => burnt.includes(v) || l.length >= 2));
}
for (let i = 0; i < 64; i++) for (let j = 0; j < 64; j++) {
  const a = [i >> 3, i & 7], c = [j >> 3, j & 7];
  if ((a[0] + a[1]) % 2 === 0 && (c[0] + c[1]) % 2) assert.equal(of([a, c])[1].size, 31);
}
{
  const trip = Array.from({ length: 8 }, (_, r) => [r, 0]);
  for (let r = 7; r >= 0; r--) for (let k = 0; k < 7; k++) trip.push([r, r % 2 ? 1 + k : 7 - k]);
  assert.equal(new Set(trip.map(String)).size, 64);
  trip.forEach(([r, c], i) => assert.equal(Math.abs(r - trip[(i + 1) % 64][0]) + Math.abs(c - trip[(i + 1) % 64][1]), 1));
}
assert(2 ** 28 > 2e8 && 2 ** 28 < 3e8 && 2 ** 30 > 1e9);

// the two crowds who ask
{
  const { one, two } = X.people;
  for (const p of [one, two]) right(p.lists, p.mate);
  const s = X.ask(one.lists, one.mate, 5);
  assert(s.free >= 0);
  const now = X.shift(one.mate, s, 5);
  right(one.lists, now);
  assert(now.every((b) => b >= 0));
  const t = X.ask(two.lists, two.mate, 3);
  same([t.free, t.people.length, t.by.size], [-1, 4, 3]);
}

// cards: every shuffle falls into four hands
for (let k = 0; k < 200; k++) {
  const pack = Array.from({ length: 52 }, (_, i) => [Math.random(), i % 13]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
  const hands = X.rounds(Array.from({ length: 13 }, (_, i) => pack.slice(4 * i, 4 * i + 4)));
  assert.equal(hands.length, 4);
  for (const h of hands) assert.equal(new Set(h).size, 13);
}
// hours: the timetable of the text
{
  const need = [[3, 5, 0], [4, 1, 3], [1, 2, 5]], text = [[1, [0, 1, 2]], [2, [0, 2, 1]], [4, [1, 0, 2]], [1, [1, 2, 0]]];
  for (const plan of [text, X.timetable(need).map((b) => [b.hours, b.mate])]) {
    const got = need.map((r) => r.map(() => 0));
    for (const [h, m] of plan) assert.equal(new Set(m).size, 3), m.forEach((c, r) => (got[r][c] += h));
    same(got, need);
    assert.equal(plan.reduce((s, b) => s + b[0], 0), 8);
  }
}
// cosets in the permutations of three things
{
  const mul = (a, b) => b.map((i) => a[i]), e = [0, 1, 2], s = [1, 0, 2], t = [1, 2, 0], tt = mul(t, t), set = (...l) => l.map(String).sort().join("|");
  same(mul(s, t), mul(tt, s));
  same(mul(s, tt), mul(t, s));
  assert.equal(new Set([e, t, tt].map((g) => set(g, mul(g, s)))).size, 3);
  assert.equal(new Set([e, t, tt].map((g) => set(g, mul(s, g)))).size, 3);
  assert.notEqual(set(t, mul(t, s)), set(t, mul(s, t)));
}

// rooks
for (const [name, most] of [["two", 2], ["block", 4], ["repaired", 5]]) {
  const { n, burnt } = X.rookBoards[name];
  assert.equal(X.match(X.goodLists(n, burnt)).size, most);
}
{
  const g = Array.from({ length: 100 }, (_, r) => Array.from({ length: 100 }, (_, c) => c).filter((c) => r >= 51 || c >= 50));
  assert.equal(X.match(g).size, 99);
  g[20].push(20);
  assert.equal(X.match(g).size, 100);
}
// ten people in a row
{
  const longest = (h, up) => {
    const l = [];
    h.forEach((x, i) => (l[i] = 1 + Math.max(0, ...h.slice(0, i).map((y, j) => (up ? y < x : y > x) ? l[j] : 0))));
    return Math.max(...l);
  };
  for (let k = 0; k < 3000; k++) {
    const h = Array.from({ length: 10 }, Math.random);
    assert(longest(h, true) >= 4 || longest(h, false) >= 4);
  }
  const nine = [3, 2, 1, 6, 5, 4, 9, 8, 7];
  same([longest(nine, true), longest(nine, false)], [3, 3]);
}

// the coin: who can win from where, by trying everything
const wins = (next, been, at) => next[at].some((w) => !been.has(w) && !wins(next, new Set([...been, w]), w));
{
  const b6 = X.boardGraph(2, 3), b9 = X.boardGraph(3, 3);
  for (let v = 0; v < 6; v++) assert(wins(b6, new Set([v]), v));
  for (let v = 0; v < 9; v++) assert.equal(wins(b9, new Set([v]), v), v % 2 === 1);
  // the page plays a winning move whenever there is one
  for (const g of [b6, b9, X.boardGraph(3, 4)])
    for (let v = 0; v < g.length; v++) {
      const go = (been, at) => {
        if (!wins(g, been, at)) return;
        const w = X.coinMove(g, been, at), then = new Set([...been, w]);
        assert(!wins(g, then, w));
        for (const u of g[w]) if (!then.has(u)) go(new Set([...then, u]), u);
      };
      go(new Set([v]), v);
    }
}

// two answers on top of each other
const at12 = Array.from({ length: 12 }, (_, i) => [i % 4, Math.floor(i / 4)]);
for (let k = 0; k < 300; k++) {
  let [one, two] = X.twoAnswers(at12, 1.6);
  const size = (m) => m.filter((v) => v >= 0).length / 2, a = size(one), b = size(two), all = X.overlay(one, two);
  assert.equal(all.reduce((s, p) => s + p.ahead, 0), b - a);
  assert(all.every((p) => Math.abs(p.ahead) <= 1 && (!p.closed || p.points.length % 2 === 0)));
  for (const p of all) if (p.ahead > 0) [one, two] = X.exchange(one, two, p.points);
  one.forEach((w, v) => w < 0 || assert.equal(one[w], v));
  assert(size(one) >= b);
}

// one crowd
assert(X.sixteen.every((l) => l.length === 3));
assert.equal(X.crowdMatch(X.sixteen).length, 7);
same(X.parts(X.sixteen, [0]).map((p) => p.length), [5, 5, 5]);
{
  // Tutte's condition against trying, for small crowds by chance
  for (let k = 0; k < 400; k++) {
    const n = 2 + (k % 6), next = Array.from({ length: n }, () => []);
    for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) if (Math.random() < 0.45) next[i].push(j), next[j].push(i);
    const fine = subsets(n).every((s) => X.parts(next, s).filter((p) => p.length % 2).length <= s.length);
    assert.equal(fine, 2 * X.crowdMatch(next).length === n);
  }
}
// the solid, and its picture: the inner triangles fill the outer one without overlapping
{
  const { faces, flat, next } = X.ico;
  assert.equal(faces.length, 20);
  assert(next.every((l) => l.length === 3));
  assert.equal(X.crowdMatch(next).length, 10);
  const area = ([a, b, c]) => Math.abs((flat[b][0] - flat[a][0]) * (flat[c][1] - flat[a][1]) - (flat[c][0] - flat[a][0]) * (flat[b][1] - flat[a][1])) / 2;
  const sum = faces.slice(0, 19).reduce((s, f) => s + area(f), 0);
  assert(Math.abs(sum - area(faces[19])) < 1e-9);
}

// the trick: five cards, a row of four
assert.equal(5 * 4 * 3 * 2, 120);
{
  // the same with three cards and a row of two: 6 rows for each set, so up to 8 cards
  const trick = (N) => {
    const lists = [], row = (a, b) => a * N + b;
    for (let a = 0; a < N; a++) for (let b = a + 1; b < N; b++) for (let c = b + 1; c < N; c++) lists.push([row(a, b), row(b, a), row(a, c), row(c, a), row(b, c), row(c, b)]);
    return X.match(lists).size === lists.length;
  };
  assert(trick(8) && !trick(9));
}
// a tournament
for (let k = 0; k < 200; k++) {
  const n = 6, days = [];
  for (let d = 0; d < n - 1; d++) {
    const games = [[n - 1, d]];
    for (let i = 1; i < n / 2; i++) games.push([(d + i) % (n - 1), (d - i + n - 1) % (n - 1)]);
    days.push(games.map((g) => g[Math.floor(Math.random() * 2)]));
  }
  assert.equal(X.match(days).size, n - 1);
}
