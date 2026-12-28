// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i);
let seed = 5;
const rnd = (a = 0, b = 1) => ((seed = (seed * 16807) % 2147483647), a + ((b - a) * seed) / 2147483647);
const near = (a, b, e = 1e-6) => assert(Math.abs(a - b) < e, `${a} ${b}`);
const point = () => [rnd(20, 620), rnd(20, 400)];
const { some, dot, dist, mix, sub } = X;

// the museum: all pairs meet exactly if there is a moment for all; three visits with a lunch between
for (let k = 0; k < 2000; k++) {
  const v = range(4).map(() => { const a = Math.floor(rnd(0, 8)); return [a, a + Math.floor(rnd(0, 7))]; });
  assert.equal(some(v, 2).every(([a, b]) => X.meet(a, b)), X.moment(v) !== null);
}
assert.equal((20 * 19) / 2, 190);
assert.equal((1000 * 999 * 998) / 6, 166167000);

// two camps: the point is a mix of both, and lies in all four sets
for (let k = 0; k < 500; k++) {
  const p = range(4).map(point), c = X.camps(p), P = c.plus.reduce((s, i) => s + c.a[i], 0);
  near(c.a.reduce((s, x) => s + x, 0), 0);
  near(dist(mix(c.minus.map((i) => p[i]), c.minus.map((i) => -c.a[i] / P)), c.point), 0);
  range(4).forEach((i) => { const t = range(4).filter((j) => j !== i).map((j) => p[j]); near(dist(X.nearest({ corners: t }, c.point), c.point), 0); });
}
assert.deepEqual(X.camps([[0, 0], [2, 0], [3, 3], [0, 2]]).point, [1, 1]);
near(4 * 0 + 2 * 3, 3 * 2 + 3 * 0);
assert(3 * 1.25 + 1.25 === 5);
for (const [x, y] of [[0, 0], [0, 4], [1, 1]]) assert(3 * x + y <= 4);

// the smallest coin: covers all, its centre is the mix, the balance, no better centre; three decide; the bound of Jung
for (let k = 0; k < 300; k++) {
  const p = range(7).map(point), c = X.coin(p), on = c.hold.map((i) => p[i]);
  near(dist(mix(on, c.w), c.c), 0, 1e-5);
  assert(p.every((q) => dist(q, c.c) <= c.r + 1e-5));
  near(Math.max(...some(p, 3).map((g) => X.coin(g).r)), c.r);
  assert(c.r <= Math.max(...some(p, 2).map(([a, b]) => dist(a, b))) / Math.sqrt(3) + 1e-6);
  const x = point();
  near(on.reduce((s, q, i) => s + c.w[i] * dist(q, x) ** 2, 0), dist(x, c.c) ** 2 + c.r ** 2, 1e-3);
  assert.equal(X.covered(p, 3, c.r + 1e-7), 35);
}
near(X.coin([[0, 0], [2, 0], [1, Math.sqrt(3)]]).r, 2 / Math.sqrt(3));
{
  const c = X.coin([[-5, 0], [5, 0], [0, 1]]);
  assert.deepEqual([c.c, c.r], [[0, 0], 5]);
  near(dist([0, -12], [5, 0]), 13);
  near(dist([0, -12], [0, 1]), 13);
}
assert(10 / Math.sqrt(3) < 5.78 && 10 / Math.sqrt(3) > 5.77 && 10 / Math.SQRT2 < 7.08);
// three coins, and the slip of paper
{
  const a = [[-0.9, 0], [0.9, 0], [0, 1.5]], c = X.coin(a);
  near(c.r ** 2, 1.0404);
  [0.34, 0.34, 0.32].forEach((w, i) => near(w, c.w[c.hold.indexOf(i)]));
  assert(some(a, 2).every(([p, q]) => dist(p, q) < 2));
}
// walls: they hold the shapes, and with the weights they add up to a negative number
{
  const base = [{ disc: [225, 235], r: 100 }, { corners: [[230, 90], [430, 120], [300, 285]] }, { corners: [[275, 190], [450, 165], [475, 300], [300, 325]] }, { corners: [[180, 310], [440, 180]] }];
  assert.equal(X.touch(base, [640, 420]).r, 0);
  let apart = 0;
  for (let k = 0; k < 150; k++) {
    const s = base.map((b) => X.moved(b, [rnd(-80, 80), rnd(-60, 60)])), t = X.touch(s, [640, 420]);
    if (!t.r) { for (const b of s) assert(dist(t.c, X.nearest(b, t.c)) < 0.02); continue; }
    if (t.r < 2) continue;
    apart++;
    near(t.w.reduce((a, b) => a + b, 0), 1);
    assert(t.gap < 0.06 * t.r + 0.1, `${t.gap} ${t.r}`);
    for (const i of t.hold) {
      const p = t.points[i], n = sub(p, t.c), f = (x) => dot(sub(x, p), n) / t.r;
      if (s[i].disc) assert(f(s[i].disc) >= s[i].r - 0.2);
      else for (const q of s[i].corners) assert(f(q) >= -0.2, `${f(q)}`);
    }
  }
  assert(apart > 30);
}
// five demands
{
  const demand = [([x, y]) => y - x - 1, ([x, y]) => 4 - x - 2 * y, ([, y]) => 3 - y, ([x]) => x - 1, ([x, y]) => x + y - 2];
  for (let k = 0; k < 50; k++) { const p = [rnd(-9, 9), rnd(-9, 9)]; near(2 * demand[0](p) + demand[1](p) + 3 * demand[3](p), -1); }
  [[0, [1, 1]], [1, [1, 3]], [3, [0, 2]]].forEach(([out, p]) => demand.forEach((d, i) => i !== out && assert(d(p) >= 0)));
}
// gates: for random rows, a track through all exactly if for each three; the best line for four points
{
  const box = [[-99, -99], [99, -99], [99, 99], [-99, 99]];
  let yes = 0;
  for (let k = 0; k < 400; k++) {
    const g = range(5).map((i) => { const a = rnd(-1, 1); return [i, a, a + rnd(0.3, 1.6)]; }), all = X.tracks(g, box).length > 0;
    yes += all;
    assert.equal(some(g, 3).every((h) => X.tracks(h, box).length > 0), all);
  }
  assert(yes > 40 && yes < 360);
  // the two rows of the piece
  assert(X.tracks([[-3, -1.6, -0.2], [-2, -0.8, 0.6], [-1, -0.7, 0.5], [1, 0.1, 1.2], [2.5, 1, 2.4]], [[-1.2, -1.9], [1.2, -1.9], [1.2, 1.9], [-1.2, 1.9]]).length);
  assert(!X.tracks([[-3, -1.6, -0.2], [-2, 0.2, 1.6], [-1, -1.5, -0.3], [1, 0.4, 1.6], [2.5, 0.2, 1.6]], box).length);
  const p = [[0, 0], [1, 3], [2, 1], [3, 4]];
  assert.deepEqual(some(p, 3).map(X.error).map((e) => Math.max(e, 1.25)), [1.25, 1.25, 1.25, 1.25]);
  near(X.error(p.slice(0, 3)), 1.25);
  for (const [x, y] of p) near(Math.abs(y - x / 2 - 1.25), 1.25);
}
// the gallery: one room can be seen from one place, the other shows all pairs but not all threes
{
  const grid = range(125).flatMap((i) => range(82).map((j) => [10 + 5 * i, 8 + 5 * j])), BOX = [[0, 0], [640, 0], [640, 420], [0, 420]];
  for (const name of ["star", "wheel"]) {
    const room = X.rooms[name], pics = X.pictures(room), h = X.heart(room, BOX), places = grid.filter((x) => X.inRoom(room, x));
    const views = places.map((x) => pics.map((p) => X.sees(room, x, p)));
    assert.equal(h.length > 0, name === "star");
    assert(some(range(pics.length), 2).every(([i, j]) => views.some((v) => v[i] && v[j])), name);
    assert.equal(some(range(pics.length), 3).every(([i, j, k]) => views.some((v) => v[i] && v[j] && v[k])), name === "star");
    views.forEach((v, n) => v.every(Boolean) && places.forEach((y, m) => m % 40 || assert(X.sees(room, places[n], y))));
    assert.equal(views.some((v) => v.every(Boolean)), name === "star");
  }
}
{
  const f = ([m, k]) => Math.abs(k) <= Math.sqrt(1 + m * m) + 1e-12;
  assert(f([-1, Math.SQRT2]) && f([1, Math.SQRT2]) && !f([0, Math.SQRT2]));
}
// the middle of a crowd: a place with a third always exists; the trap; the vote
for (let k = 0; k < 12; k++) {
  const crowd = range(15).map(point), n = Math.max(...range(63).flatMap((i) => range(41).map((j) => X.depth(crowd, [10 + 10 * i, 10 + 10 * j]).n)));
  assert(n >= 5, String(n));
}
{
  const trap = [...range(50).map(() => [-1, 2]), ...range(50).map(() => [2, -1]), [0, 0]];
  assert.equal(X.depth(trap, [0, 0]).n, 1);
  const three = [...range(5).map(() => [0, 0]), ...range(5).map(() => [10, 0]), ...range(5).map(() => [3, 9])];
  for (let k = 0; k < 500; k++) {
    const z = [rnd(-2, 12), rnd(-2, 11)];
    assert(X.depth(three, z).n <= 5);
    assert([[0, 0], [10, 0], [3, 9]].some((a, i, t) => { // the foot on one of the lines wins two groups
      const [p, q] = [a, t[(i + 1) % 3]], d = sub(q, p), w = X.add(p, d, dot(sub(z, p), d) / dot(d, d));
      return dist(w, p) < dist(z, p) && dist(w, q) < dist(z, q);
    }));
  }
}
// whole points: four without a whole middle exist, five never
{
  const all = range(4).flatMap((x) => range(4).map((y) => [x, y]));
  assert(some(all, 4).some((g) => !X.whole(g).length));
  assert(some(all, 5).every((g) => X.whole(g).length));
  // sets of whole points: hulls of random subsets of a 4 by 4 field, any four share one, then all do
  const inHull = (x, s) => s.length && (s.some((p) => dist(p, x) < 1e-9) || some(s, 2).some((g) => X.weights(x, g)) || some(s, 3).some((g) => X.weights(x, g)));
  let tight = 0;
  for (let k = 0; k < 3000; k++) {
    const sets = range(5).map(() => { const s = all.filter(() => rnd() < 0.5); return s.length ? all.filter((x) => inHull(x, s)) : all; });
    const share = (g) => all.some((x) => g.every((s) => s.includes(x)));
    if (some(sets, 4).every(share)) assert(share(sets)), tight++;
  }
  assert(tight > 20);
}
assert.equal(2 ** 10, 1024);
// sheep and goats: the corners of a square, opposite corners alike
{
  const c = [[0, 0, 1], [1, 1, 1], [0, 1, -1], [1, 0, -1]], ok = (g) => range(4000).some(() => { const [u, v, w] = [rnd(-1, 1), rnd(-1, 1), rnd(-1, 1)]; return g.every(([x, y, s]) => s * (u * x + v * y + w) > 0); });
  assert(some(c, 3).every(ok) && !ok(c));
}
assert.equal(6 ** 2, 36);
console.log("helly: all right");
