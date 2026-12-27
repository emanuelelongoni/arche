// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const without = (g, v) => ({ n: g.n - 1, lines: g.lines.filter((l) => !l.includes(v)).map((l) => l.map((x) => (x > v ? x - 1 : x))) });
const all = (n) => ({ n, lines: X.range(n).flatMap((j) => X.range(j).map((i) => [i, j])) });
const cycle = (n) => ({ n, lines: X.range(n).map((i) => [i, (i + 1) % n]) });
const choose = (n, k) => X.range(k).reduce((p, i) => (p * (n - i)) / (i + 1), 1);
let seed = 7;
const dice = () => ((seed = (seed * 48271) % 2147483647) / 2147483647);

// the coins: no overlap, 34 contacts, four colours, and three without any one coin
const c = X.coins();
for (let i = 0; i < 19; i++) for (let j = 0; j < i; j++) assert(Math.hypot(c.at[i][0] - c.at[j][0], c.at[i][1] - c.at[j][1]) > 1 - 1e-9);
assert.equal(c.lines.length, 34);
assert.equal(X.needs(c), 4);
for (let v = 0; v < 19; v++) assert.equal(X.needs(without(c, v)), 3);
assert(3 ** 19 > 1e9);
// easy ones first, with every choice among equals
const tree = { n: 8, lines: [[0, 1], [0, 2], [0, 4], [2, 3], [4, 5], [4, 6], [6, 7]] }, size = X.neighbours(tree).map((s) => s.size);
const first = (order) => order.reduce((k, v) => ((k[v] = X.range(9).slice(1).find((i) => ![...X.neighbours(tree)[v]].some((w) => k[w] === i))), k), []);
assert.deepEqual(size, [3, 1, 2, 1, 3, 1, 2, 1]);
assert.equal(Math.max(...first([1, 3, 5, 7, 2, 6, 4, 0])), 4);
assert.equal(Math.max(...first([1, 3, 5, 7, 2, 6, 0, 4])), 4);
assert.equal(X.needs(tree), 2);

// the towns: over all directions the shortest longest drive has as many crossings as colours are needed
for (const g of [X.towns.four, X.towns.wheel, X.towns.net, cycle(5), tree]) {
  let least = 99;
  if (g.lines.length > 12) {
    // the net: numbers from a colouring, and never fewer than three because of the triangles
    const k = X.colouring(g, 3);
    least = X.longest({ n: g.n, lines: g.lines.map(([u, v]) => (k[u] < k[v] ? [u, v] : [v, u])) }).length;
  } else for (let m = 0; m < 2 ** g.lines.length; m++) least = Math.min(least, X.longest({ n: g.n, lines: g.lines.map(([u, v], i) => ((m >> i) & 1 ? [u, v] : [v, u])) }).length);
  assert.equal(least, X.needs(g));
}
assert.equal(X.needs(X.towns.wheel), 4);
for (const t of Object.values(X.towns)) assert(X.longest(t).length > X.needs(t) || t === X.towns.four);

// the polynomial, by taking lines away
const value = (g, q) => {
  if (!g.lines.length) return q ** g.n;
  const [[u, v], ...rest] = g.lines, less = { n: g.n, lines: rest };
  return value(less, q) - value(X.unite({ ...less, at: X.range(g.n).map(() => [0, 0]) }, u, v), q);
};
const count = (g, q) => X.range(q ** g.n).filter((m) => g.lines.every(([u, v]) => Math.floor(m / q ** u) % q !== Math.floor(m / q ** v) % q)).length;
const free = (g) => X.range(2 ** g.lines.length).filter((m) => {
  let lines = g.lines.map(([u, v], i) => ((m >> i) & 1 ? [u, v] : [v, u])), left = X.range(g.n);
  for (;;) {
    const top = left.filter((v) => !lines.some((l) => l[1] === v));
    if (!top.length) return !left.length;
    left = left.filter((v) => !top.includes(v));
    lines = lines.filter((l) => !top.includes(l[0]));
  }
}).length;
for (const g of [cycle(3), cycle(4), cycle(5), cycle(6), all(4), all(5), tree, X.towns.wheel]) {
  for (const q of [0, 1, 2, 3]) assert.equal(value(g, q), q ? count(g, q) : 0);
  assert.equal(free(g), (-1) ** g.n * value(g, -1));
}
for (let n = 3; n < 9; n++) for (let q = -3; q < 5; q++) assert.equal(value(cycle(n), q), (q - 1) ** n + (-1) ** n * (q - 1));
assert.equal(count(cycle(4), 3), 18);
assert.equal(value(cycle(4), -1), 14);
assert.equal(value(cycle(3), -1), -6);
assert.equal(free(all(5)), 120);

// fourteen fields, and the circles are where a difference vanishes
const fields = new Set();
for (let x = -4; x <= 4; x += 0.02) for (let y = -4; y <= 4; y += 0.02) fields.add(X.differences([x + 0.003, y + 0.007]).map(Math.sign).join());
assert.equal(fields.size, 14);
X.circles.forEach(([x, y, r], i) => X.range(12).forEach((k) => near(X.differences([x + r * Math.cos(k), y + r * Math.sin(k)])[i], 0)));
near(X.differences([0.3, 1.2]).reduce((s, d) => s + d), 0);

// tickets
const shift = (k, n) => {
  let rows = X.range(n).map((a) => [a]);
  for (let i = 1; i < k; i++) rows = rows.flatMap((r) => X.range(n).filter((x) => x > r.at(-1)).map((x) => [...r, x]));
  const name = new Map(rows.map((r, i) => [r.join(), i]));
  return { n: rows.length, lines: rows.flatMap((r, i) => X.range(n).filter((x) => x > r.at(-1)).map((x) => [i, name.get([...r.slice(1), x].join())])) };
};
for (const [n, q] of [[2, 1], [3, 2], [4, 2], [5, 3], [8, 3], [9, 4]]) assert.equal(X.needs(shift(2, n)), q);
for (const n of [4, 5, 8]) assert.equal(X.clashes(n, (i, j) => X.digit(i, j, Math.ceil(Math.log2(n)))).length, 0);
assert.equal(X.clashes(70, (i, j) => X.digit(i, j, 10)).length, 0);
assert(X.needs(shift(3, 5)) <= 3);
// the shortest closed walk of odd length among the journeys that pass k stations has exactly 2k + 1 steps
for (const [k, n] of [[1, 5], [2, 7], [3, 8], [4, 10]]) {
  const g = shift(k, n), near = X.neighbours(g).map((s) => [...s]);
  let least = 99;
  for (let o = 0; o < g.n; o++) {
    let now = new Set([o]);
    for (let t = 1; t < least; t++) {
      now = new Set([...now].flatMap((v) => near[v]));
      if (t % 2 && now.has(o)) least = t;
    }
  }
  assert.equal(least, 2 * k + 1);
}
// striking out the turns
for (let t = 0; t < 40; t++) for (const k of [2, 3, 4]) {
  let w = X.oddWalk(k, k + 6, 2 * k + 5, dice);
  while (w[0].length > 1) {
    const bend = X.turns(w).filter((x) => x).length, low = X.strike(w);
    assert(bend >= 2 && bend % 2 === 0 && low.length === w.length - bend);
    low.forEach((a, i) => {
      const b = low[(i + 1) % low.length];
      assert(a.length === 1 ? a[0] !== b[0] : a.slice(1).join() === b.slice(0, -1).join() || b.slice(1).join() === a.slice(0, -1).join());
    });
    w = low;
  }
  assert(w.length >= 3 && w.length % 2);
}

// boxes
near((choose(179, 90) / choose(200, 90)) * 1e6, 1.4, 0.1);
const groups = (n, k) => X.range(2 ** n).filter((m) => m.toString(2).replaceAll("0", "").length === k);
const cards = (n, k) => {
  const g = groups(n, k);
  return { n: g.length, lines: g.flatMap((a, i) => g.slice(0, i).flatMap((b, j) => (a & b ? [] : [[j, i]]))) };
};
for (const [n, k] of [[4, 2], [5, 2], [6, 2], [7, 3], [4, 1]]) assert.equal(X.needs(cards(n, k)), n - 2 * k + 2);
assert.equal(Math.ceil(8 / 3), 3);

// two teams: the numbers of mixed triangles, over labels by chance that keep both rules
const label = (n, m) => {
  const list = X.words(n), lab = new Map(), order = [...list].sort(() => dice() - 0.5);
  for (const w of order) {
    if (lab.has(w.join())) continue;
    const no = new Set(list.filter((v) => lab.has(v.join()) && (X.grows(v, w) || X.grows(w, v))).map((v) => -lab.get(v.join())));
    const open = X.range(m).flatMap((i) => [i + 1, -i - 1]).filter((x) => !no.has(x));
    if (!open.length) return null;
    const x = open[Math.floor(dice() * open.length)];
    lab.set(w.join(), x), lab.set(X.opposite(w).join(), -x);
  }
  return lab;
};
for (const [n, m] of [[2, 3], [3, 4], [3, 6], [4, 9]]) {
  const rows = X.ladders(n), half = rows.filter((r) => r.at(-1).at(-1) > 0);
  let done = 0;
  for (let t = 0; t < 1500 && done < 60; t++) {
    const lab = label(n, m);
    if (!lab) continue;
    done++;
    const kind = (r) => X.mixed(r.map((w) => lab.get(w.join())));
    assert.equal(rows.filter((r) => kind(r) > 0).length % 2, 1);
    assert.equal(half.filter((r) => kind(r)).length % 2, 1);
  }
  assert(done > 5, `${n} ${m} ${done}`);
}
// with two numbers three letters never work: all labels of the 13 pairs of opposite words
{
  const list = X.words(3).filter((w) => w.find((x) => x) > 0), pairs = [];
  list.forEach((v, i) => list.forEach((w, j) => [1, -1].forEach((s) => X.grows(v, s > 0 ? w : X.opposite(w)) && pairs.push([i, j, s]))));
  let good = 0;
  const lab = [], go = (i) => {
    if (i === list.length) return good++;
    for (lab[i] of [1, -1, 2, -2]) if (pairs.every(([a, b, s]) => Math.max(a, b) !== i || lab[a] !== -s * lab[b])) go(i + 1);
  };
  go(0);
  assert.equal(good, 0);
}
// taking one word away: one way if mixed, otherwise none or two
for (let n = 2; n < 6; n++) for (let t = 0; t < 4000; t++) {
  const row = X.range(n).map(() => (1 + Math.floor(dice() * 6)) * (dice() < 0.5 ? 1 : -1));
  if (row.some((x) => row.includes(-x))) continue;
  const ways = row.filter((_, i) => X.mixed(row.filter((_, j) => j !== i)) > 0).length;
  assert(X.mixed(row) ? ways === 1 : ways === 0 || ways === 2);
}
// the labels from the boxes keep the rules if the boxes do: seven people, pairs, the usual boxes with one more than allowed
{
  const n = 6, k = 2, list = X.words(n), team = (w, s) => X.range(n).filter((i) => w[i] === s);
  const box = (g) => Math.min(g[0] + 1, n - 2 * k + 2), low = (t) => (t.length < k ? 99 : Math.min(...t.flatMap((a, i) => t.slice(i + 1).map((b) => box([a, b])))));
  const lab = (w) => {
    const [p, m] = [team(w, 1), team(w, -1)];
    if (p.length + m.length <= 2 * k - 2) return (p.length + m.length) * w.find((x) => x);
    return low(p) < low(m) ? 2 * k - 2 + low(p) : -(2 * k - 2 + low(m));
  };
  for (const v of list) {
    assert.equal(lab(X.opposite(v)), -lab(v));
    for (const w of list) if (X.grows(v, w)) assert.notEqual(lab(v), -lab(w));
  }
}

// building: every coupling and every union keeps the need for four colours
for (let t = 0; t < 60; t++) {
  let g = X.block();
  for (let s = 0; s < 6; s++) {
    if (g.n < 14 && (dice() < 0.6 || g.n === 4)) g = X.couple(g, Math.floor(dice() * g.lines.length));
    else {
      const [u, v] = [Math.floor(dice() * g.n), Math.floor(dice() * g.n)];
      g = X.unite(g, u, v);
    }
    assert.equal(X.colouring(g, 3), null);
    assert.equal(new Set(g.lines.map((l) => [...l].sort((a, b) => a - b).join())).size, g.lines.length);
    assert.equal(X.relax(g).at.flat().every(Number.isFinite), true);
  }
}
const two = X.couple(X.block(), 0);
assert.deepEqual([two.n, two.lines.length], [7, 11]);
assert(X.range(7).some((u) => X.range(u).some((v) => X.isWheel(X.unite(two, u, v)))));

// the problems
const prime = (x) => x > 1 && X.range(x).slice(2).every((d) => x % d);
for (const a of [0, 2, 5, 7]) for (const b of [0, 2, 5, 7]) assert(a >= b || prime(b - a));
assert(2 ** 9 < 1000 && 2 ** 10 >= 1000);
