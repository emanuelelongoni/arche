// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => [...Array(n).keys()], close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(n * rnd());

// the hall
assert.deepEqual([X.pictures(10).all.length, X.pictures(10).seen.length], [30, 20]);
for (const R of [100, 400]) { const N = X.pictures(R).all.length + 1; assert(Math.PI * (R - 5) ** 2 <= 12 * N && 12 * N <= Math.PI * (R + 5) ** 2); }
for (const rule of ["same", "mirror"]) {
  // the field of pictures does not jump when somebody goes through a door
  let me = { x: 0.2, y: 0.3, hand: 1 };
  for (let i = 0; i < 400; i++) {
    const [dx, dy] = [[0.5, 0], [-0.5, 0], [0, 0.5], [0, -0.5]][int(4)], next = X.step(rule, me, dx, dy);
    const all = (m) => range(9).flatMap((a) => range(9).map((b) => X.image(rule, m, a - 4, b - 4)));
    const moved = all(me).map((p) => ({ x: p.x + p.hand * me.hand * dx, y: p.y + dy, hand: p.hand })), now = all(next);
    moved.filter((p) => Math.abs(p.x) < 6 && Math.abs(p.y) < 8).forEach((p) => assert(now.some((q) => Math.hypot(p.x - q.x, p.y - q.y) < 1e-6 && p.hand === q.hand)));
    me = next;
  }
}

// nets that lie evenly over others: the doors above belong one to one to the doors below
const evenly = (up, low, over) => X.doors(up).forEach((d, x) => assert.deepEqual(d.map(([, y]) => over(y)).sort(), X.doors(low)[over(x)].map(([, y]) => y).sort()));
evenly(X.cube, X.nets.four, X.below);
range(8).forEach((v) => range(4).filter((r) => r !== X.below(v)).forEach((r) => assert.equal(X.below(X.follow(v, r)), r)));
assert.equal([1, 2, 0].reduce(X.follow, 0), 7);
const under = (s) => ({ rooms: range(s.pairs), roads: s.roads.map(([u, v]) => [s.number[u] - 1, s.number[v] - 1].sort((a, b) => a - b).join()).filter((r, i, l) => l.indexOf(r) === i).map((r) => r.split(",").map(Number)) });
const [petersen, six] = [under(X.solids.twelve), under(X.solids.twenty)];
assert.deepEqual([petersen.rooms.length, petersen.roads.length, six.rooms.length, six.roads.length], [10, 15, 6, 15]);
assert.deepEqual([X.solids.twelve.pts.length, X.solids.twelve.roads.length, X.solids.twenty.pts.length, X.solids.twenty.roads.length], [20, 30, 12, 30]);
evenly(X.solids.twelve.pts ? { rooms: X.solids.twelve.pts, roads: X.solids.twelve.roads } : 0, petersen, (v) => X.solids.twelve.number[v] - 1);
evenly({ rooms: X.solids.twenty.pts, roads: X.solids.twenty.roads }, six, (v) => X.solids.twenty.number[v] - 1);
// shortest ways round, and how far opposite corners are apart
const far = (net, x) => { const d = Array(net.rooms.length).fill(Infinity), q = [x]; d[x] = 0; for (const v of q) X.doors(net)[v].forEach(([, y]) => d[y] === Infinity && ((d[y] = d[v] + 1), q.push(y))); return d; };
const girth = (net) => Math.min(...net.roads.map((r, k) => 1 + far({ rooms: net.rooms, roads: net.roads.filter((_, j) => j !== k) }, r[0])[r[1]]));
const twelve = { rooms: X.solids.twelve.pts, roads: X.solids.twelve.roads };
assert.deepEqual([girth(twelve), girth(petersen)], [5, 5]);
range(20).forEach((v) => assert.equal(far(twelve, v)[X.solids.twelve.opposite[v]], 5));

// unfolded nets: each walk but the first has as many longer ones as its room has doors, less one
for (const net of Object.values(X.nets)) for (const x of range(net.rooms.length)) {
  const list = X.unfold(net, x, 5), D = X.doors(net);
  list.forEach((w, i) => w.depth < 5 && assert.equal(list.filter((v) => v.up === i).length, D[w.room].length - (i ? 1 : 0)));
}
assert.deepEqual(range(5).map((r) => X.unfold(X.nets.four, 0, r).length), [1, 4, 10, 22, 46]);

// kinds: nothing new after n − 1 steps, and equal kinds have the same unfolded net
const shape = (net, x, r) => { const list = X.unfold(net, x, r), code = (i) => `(${list.flatMap((v, j) => (v.up === i ? [code(j)] : [])).sort().join("")})`; return code(0); };
const same = (p, q) => p.every((a, i) => p.every((b, j) => (a === b) === (q[i] === q[j])));
const wild = () => { const n = 2 + int(6); return { rooms: range(n), roads: [...range(n - 1).map((i) => [i + 1, int(i + 1)]), ...range(int(4)).map(() => [int(n), int(n)])] }; };
for (const net of [...Object.values(X.nets), ...Object.values(X.towns), ...range(60).map(wild)]) {
  const n = net.rooms.length, last = X.kinds(net, n - 1);
  assert(same(last, X.kinds(net, n + 6)));
  if (n < 6) { const s = net.rooms.map((_, x) => shape(net, x, 6)); assert(same(last, s)); }
}
assert(new Set(X.kinds(X.towns.row, 8)).size === 5 && new Set(X.kinds(X.towns.row, 3)).size === 4);
const two = X.kinds(X.towns.worlds, 11);
assert.deepEqual([...new Set(two.slice(0, 8))].sort(), [...new Set(two.slice(8))].sort());

// a ring of three rooms, and the middle of a row
for (const r of range(7)) {
  const n = 2 * r + 1, net = { rooms: range(3 + n), roads: [[0, 1], [1, 2], [2, 0], ...range(n - 1).map((i) => [3 + i, 4 + i])] }, equal = (s) => { const k = X.kinds(net, s); return k[0] === k[3 + r]; };
  assert(equal(r) && !equal(r + 1));
}

// two walkers meet all 24 pairs, and the pairs lie evenly over both worlds
const met = new Map([["0,0", [0, 0]]]);
for (const p of met.values()) range(3).forEach((c) => { const q = X.go(p, c); assert.deepEqual(X.go(q, c), p); assert.equal(X.day(q[0]), q[1] < 3); met.set(q.join(), q); });
assert.equal(met.size, 24);
X.doors(X.groups).forEach((d, u) => assert.deepEqual(d.map(([, y]) => y).sort(), range(3).map((c) => X.go([0, u], c)[1]).sort()));

// a double cover of the two groups of three never lies evenly over four rooms
for (const bits of range(16)) {
  const bit = (i, j) => (i && j ? (bits >> (2 * (i - 1) + j - 1)) & 1 : 0), net = { rooms: range(12), roads: range(3).flatMap((i) => range(3).flatMap((j) => [0, 1].map((s) => [2 * i + s, 6 + 2 * j + (s ^ bit(i, j))]))) }, D = X.doors(net), c = Array(12).fill(-1);
  const fine = (v) => { const l = D[v].map(([, y]) => c[y]).filter((k) => k >= 0); return new Set(l).size === l.length && !l.includes(c[v]); };
  const go = (v) => v === 12 || range(4).some((k) => { c[v] = k; const ok = fine(v) && D[v].every(([, y]) => fine(y)) && go(v + 1); if (!ok) c[v] = -1; return ok; });
  assert(!go(0));
}

// the ring: the half turn sends (u, v) to (−u, −v), tested for 50 pairs, and leaves four points in their places
for (const [u, v] of range(50).map(() => [7 * rnd(), 7 * rnd()])) X.halfTurn(X.ringAt(u, v), Math.PI).forEach((c, i) => close(c, X.ringAt(-u, -v)[i]));

for (const [u, v] of [[0, 0], [0, Math.PI], [Math.PI, 0], [Math.PI, Math.PI]]) X.halfTurn(X.ringAt(u, v), Math.PI).forEach((c, i) => close(c, X.ringAt(u, v)[i]));

// polynomials: x³ − 3x − w has a double root for w = 2 and for w = −2, and for five w between them three different real roots
for (const x of [-2.5, -1, 0.3, 2, 4]) close(x ** 3 - 3 * x - 2, (x - 2) * (x + 1) ** 2), close(x ** 3 - 3 * x + 2, (x + 2) * (x - 1) ** 2);
for (const w of [-1.9, -1, 0, 0.7, 1.9]) assert([-2, -1, 1, 2].map((x) => Math.sign(x ** 3 - 3 * x - w)).join() === "-1,1,-1,1");
// t² − 1, 2t, t² + 1 solve the case of squares, tested for three t
for (const t of [0.3, 2, -5]) close((t * t - 1) ** 2 + (2 * t) ** 2, (t * t + 1) ** 2, 1e-9);

// the train
for (const _ of range(200)) {
  const n = 1 + int(12), lamp = range(n).map(() => rnd() < 0.5);
  lamp[0] = true;
  let far = 0, found = 0;
  while (!found) { do far++; while (!lamp[far % n]); lamp[far % n] = false; if (!lamp[0]) found = far; }
  assert.equal(found, n);
}
console.log("coverings: the numbers are right");
