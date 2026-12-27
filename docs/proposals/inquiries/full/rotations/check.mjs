// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const deg = (x) => (x * Math.PI) / 180, cos = (x) => Math.cos(deg(x));
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);

// two pins: exactly the pairs of the law are tidy, as far as one sees
const reachNow = 7;
for (const m of range(2, 8))
  for (const n of range(m, 8)) {
    let g;
    for (g of X.pins(m, n, reachNow, 4000)) if (g.end) break;
    assert.equal(!g.dust, X.tidyPair(m, n), `${m}, ${n}`);
    if (X.tidyPair(m, n) && m + n > 4) {
      const at = g.all.map((e) => X.move(e, g.N, [0.31, 0.17]));
      assert(X.closest(at) > 0.05);
    }
  }

// mirrors, and the third centre; the triangle A, B, C runs with the clock
const about = (p, a, [u, v]) => {
  const c = Math.cos(a), s = Math.sin(a), x = p[0] - u, y = p[1] - v;
  return [c * x - s * y + u, s * x + c * y + v];
};
for (let k = 0; k < 50; k++) {
  const p = [Math.random(), Math.random()], a = Math.random() * 3, t = Math.random() * 1.5;
  const q = X.reflect(X.reflect(p, a, [1, 2]), a + t, [1, 2]), r = about(p, 2 * t, [1, 2]);
  close(q[0], r[0]), close(q[1], r[1]);
  const al = 0.1 + Math.random() * 1.2, be = 0.1 + Math.random() * 1.2, x = Math.tan(be) / (Math.tan(al) + Math.tan(be)), C = [x, -x * Math.tan(al)];
  const s = about(about(about(p, 2 * al, [0, 0]), 2 * be, [1, 0]), 2 * (Math.PI - al - be), C);
  close(s[0], p[0]), close(s[1], p[1]);
}
const triples = [];
for (let p = 2; p < 60; p++) for (let q = p; q < 60; q++) for (let r = q; r < 60; r++) if (Math.abs(1 / p + 1 / q + 1 / r - 1) < 1e-12) triples.push([p, q, r].join());
assert.deepEqual(triples, ["2,3,6", "2,4,4", "3,3,3"]);

// shorter arrows
for (const m of range(2, 12)) {
  const s = X.shorter([1, 0], m);
  if ([2, 3, 4, 6].includes(m)) assert.equal(s, null);
  else assert(Math.hypot(...s) < 1 && Math.hypot(...s) > 0.01);
}
close(Math.hypot(...X.shorter([1, 0], 5)), 2 * cos(72));
close(2 * cos(72), 0.618, 1e-3);

// the ball: prices, numbers of poles, and all solutions
const want = { pyramid: [4, [4, 4]], prism: [10, [2, 2, 5]], brick: [4, [2, 2, 2]], tetrahedron: [12, [2, 3, 3]], cube: [24, [2, 3, 4]], icosahedron: [60, [2, 3, 5]] };
for (const [k, [N, orders]] of Object.entries(want)) {
  const { all, tidy } = X.closure(X.groups[k]), kinds = X.poles(all);
  assert(tidy);
  assert.equal(all.length, N);
  assert.deepEqual(kinds.map((x) => x.order), orders);
  for (const x of kinds) assert.equal(x.points.length, N / x.order);
  close(kinds.reduce((s, x) => s + 1 - 1 / x.order, 0), 2 - 2 / N);
  assert.equal(kinds.reduce((s, x) => s + x.points.length, 0), kinds.length === 3 ? N + 2 : 2);
}
{
  const found = new Set();
  for (let N = 2; N <= 120; N++) {
    const grow = (l) => {
      const s = l.reduce((t, m) => t + 1 - 1 / m, 0);
      if (l.length && Math.abs(s - 2 + 2 / N) < 1e-11) found.add(`${l}:${N}`);
      if (l.length < 4) for (let m = l.at(-1) ?? 2; m <= N; m++) if (s + 1 - 1 / m < 2 - 2 / N + 1e-11) grow([...l, m]);
    };
    grow([]);
  }
  for (const f of found) {
    const [l, N] = f.split(":"), n = +N;
    assert(l === `${n},${n}` || l === `2,2,${n / 2}` || ["2,3,3:12", "2,3,4:24", "2,3,5:60"].includes(f), f);
  }
}

// the third turn on a ball, and the names
for (let k = 0; k < 50; k++) {
  const r = () => X.unit([Math.random() - 0.5, Math.random() - 0.5, Math.random() - 0.5]), a = r(), b = r(), al = Math.random() * 3, be = Math.random() * 3, p = r();
  const n = X.follow(X.name(a, al), X.name(b, be)), d = X.dot(a, b);
  close(n[0], Math.cos(al) * Math.cos(be) - Math.sin(al) * Math.sin(be) * d);
  const one = X.turn(n, p), two = X.turn(X.name(b, be), X.turn(X.name(a, al), p));
  one.forEach((x, i) => close(x, two[i]));
}
assert.deepEqual(X.follow([0, 1, 0, 0], [0, 0, 1, 0]).map((x) => x + 0), [0, 0, 0, -1]);
{
  const third = X.quiet(3, 3).map((d) => cos(d));
  assert.equal(third.length, 4);
  [Math.sqrt(5) / 3, 1 / 3, -1 / 3, -Math.sqrt(5) / 3].forEach((x, i) => close(x, third[i], 1e-6));
  for (const [p, q] of [[3, 3], [4, 4], [5, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5]]) for (const d of X.quiet(p, q)) assert(X.closure(X.twoPins(p, q, deg(d)), 130).tidy, `${p},${q},${d}`);
  for (let d = 5; d < 176; d += 3.3) assert(!X.closure(X.twoPins(3, 3, deg(d)), 130).tidy);
  close(cos(36) - cos(72), 0.5), close(cos(36), (1 + Math.sqrt(5)) / 4), close(cos(72), (Math.sqrt(5) - 1) / 4), close(cos(144), -(Math.sqrt(5) + 1) / 4);
}
{
  const h = 1 / Math.sqrt(5), P = X.twelve(h);
  for (const a of P) {
    const d = P.map((b) => X.dot(a, b));
    assert.equal(d.filter((x) => Math.abs(x - h) < 1e-9).length, 5);
    assert.equal(d.filter((x) => Math.abs(x + h) < 1e-9).length, 5);
    for (const b of P) assert(P.some((c) => Math.hypot(...X.turn(X.name(a, Math.PI / 5), b).map((x, i) => x - c[i])) < 1e-9));
  }
  const mid = (i, j, k) => X.unit([0, 1, 2].map((t) => P[i][t] + P[j][t] + P[k][t]));
  close(X.dot(mid(0, 1, 2), mid(0, 2, 3)), Math.sqrt(5) / 3);
  close((Math.acos(Math.sqrt(5) / 3) * 180) / Math.PI, 41.8, 0.05);
}

// seventeen: all bills by search, and each picture has the centres and corners of its bill
{
  const found = new Set(), M = range(2, 40);
  const lists = (rest, each, from = 2) => {
    const out = rest === 0 ? [[]] : [];
    if (rest > 0) for (const m of M) if (m >= from && each(m) <= rest + 1e-9) for (const l of lists(Math.abs(rest - each(m)) < 1e-9 ? 0 : rest - each(m), each, m)) out.push([m, ...l]);
    return out;
  };
  for (let o = 0; o <= 2; o++) for (let x = 0; x <= 2; x++) for (let h = 0; h <= 1; h++) {
    const rest = 2 - o - x - 2 * h;
    if (rest < 0) continue;
    const inside = [[]];
    const grow = (l, s) => { for (const m of M) if (m >= (l.at(-1) ?? 2) && s + 1 - 1 / m <= rest + 1e-9) inside.push([...l, m]), grow([...l, m], s + 1 - 1 / m); };
    grow([], 0);
    for (const c of inside) {
      let left = rest - c.reduce((s, m) => s + 1 - 1 / m, 0);
      if (Math.abs(left) < 1e-9) left = 0;
      if (o || !left) for (const b of left ? lists(left, (m) => (1 - 1 / m) / 2) : [[]]) found.add(X.bill({ c, b, o, x, h }));
    }
  }
  assert.equal(found.size, 17);
  assert.deepEqual([...found].sort(), X.seventeen.map((p) => X.bill(p.bill)).sort());
}
for (const p of X.seventeen) {
  assert.equal(X.cost(p.bill), 240);
  const all = X.around(p, 5), id = (g) => Math.hypot(g[0] - 1, g[1], g[2], g[3] - 1, g[4], g[5]) < 1e-6;
  const turns = all.filter((g) => g[0] * g[3] - g[1] * g[2] > 0), over = all.filter((g) => g[0] * g[3] - g[1] * g[2] < 0);
  const centres = [];
  for (const g of turns) {
    const D = (1 - g[0]) * (1 - g[3]) - g[1] * g[2];
    if (D < 1e-9) continue;
    const c = [((1 - g[3]) * g[4] + g[1] * g[5]) / D, ((1 - g[0]) * g[5] + g[2] * g[4]) / D];
    const [u, v] = X.inNet(p.net, c);
    if (u > -1e-6 && u < 1 - 1e-6 && v > -1e-6 && v < 1 - 1e-6 && !centres.some((e) => Math.hypot(e[0] - c[0], e[1] - c[1]) < 1e-6)) centres.push(c);
  }
  const fix = (g, c) => Math.hypot(X.put(g, c)[0] - c[0], X.put(g, c)[1] - c[1]) < 1e-6;
  const inside = [], corner = [], done = [];
  for (const c of centres) {
    if (done.some((d) => all.some((g) => Math.hypot(X.put(g, d)[0] - c[0], X.put(g, d)[1] - c[1]) < 1e-6))) continue;
    done.push(c);
    (over.some((g) => fix(g, c)) ? corner : inside).push(turns.filter((g) => fix(g, c)).length);
  }
  assert.deepEqual(inside.sort(), [...p.bill.c].sort(), X.bill(p.bill));
  assert.deepEqual(corner.sort(), [...p.bill.b].sort(), X.bill(p.bill));
  // a border needs a mirror, and there is none without one
  const mirror = over.some((g) => id(X.after(g, g)));
  assert.equal(mirror, p.bill.o > 0, X.bill(p.bill));
}

// the bags: the tiles fill the plane once, and the angles at the corners fit
for (const b of Object.values(X.bags)) {
  const n = b.at.length;
  close(b.order.reduce((s, m) => s + 1 - 1 / m, 0), 2);
  b.at.forEach((p, i) => {
    const u = b.at[(i + 1) % n], v = b.at[(i + n - 1) % n], ang = Math.acos(((u[0] - p[0]) * (v[0] - p[0]) + (u[1] - p[1]) * (v[1] - p[1])) / Math.hypot(u[0] - p[0], u[1] - p[1]) / Math.hypot(v[0] - p[0], v[1] - p[1]));
    close(ang, Math.PI / b.order[i], 1e-6);
  });
  const all = X.tiles(b, 5), flip = b.at.map(([x, y]) => [x, -y]).reverse();
  const inPoly = (P, [x, y]) => P.every((p, i) => { const q = P[(i + 1) % n]; return (q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0]) > 1e-9; });
  for (let k = 0; k < 200; k++) {
    const p = [Math.random() * 2 - 0.5, Math.random() * 2 - 1];
    assert.equal(all.flatMap((g) => [b.at.map((q) => X.put(g, q)), flip.map((q) => X.put(g, q))]).filter((P) => inPoly(P, p)).length, 1);
  }
}

// worlds: the kind, the angles, and that one always arrives
for (const [p, q, r, k] of [[2, 3, 5, 1], [2, 2, 7, 1], [3, 3, 3, 0], [2, 3, 6, 0], [2, 3, 7, -1], [4, 5, 6, -1], [8, 8, 8, -1]]) {
  const w = X.world(p, q, r);
  assert.equal(w.kind, k);
  for (let i = 0; i < 300; i++) {
    const a = Math.random() * 7, t = 0.93 * Math.sqrt(Math.random()), h = w.heights(t * Math.cos(a), t * Math.sin(a));
    assert(w.crossings(h) >= 0);
  }
}
{
  let best = 9, who;
  for (let p = 2; p < 50; p++) for (let q = p; q < 50; q++) for (let r = q; r < 50; r++) { const x = 1 - 1 / p - 1 / q - 1 / r; if (x > 1e-9 && x < best - 1e-12) (best = x), (who = [p, q, r].join()); }
  assert.equal(who, "2,3,7"), close(best, 1 / 42);
}
close(180 * (1 / 2 + 1 / 3 + 1 / 7), 175.7, 0.05);

// walks and twins
{
  const all = X.sieve(6);
  for (const n of all) {
    const m = X.tenth(n), [x, y] = X.place(n), [u, v] = X.place(m), c = cos(36), s = Math.sin(deg(36));
    close(c * x - s * y, u), close(s * x + c * y, v);
    assert(X.kept(m));
    if (n.some((t) => t)) { const e = X.place(n).concat(X.twin(n)), N = (e[0] ** 2 + e[1] ** 2) * (e[2] ** 2 + e[3] ** 2); assert(Math.round(N) >= 1), close(N, Math.round(N), 1e-6); }
  }
  assert(X.closest(all.map(X.place)) >= 0.25);
  // walking finds all of them
  let n = 0;
  for (const a of range(-9, 9)) for (const b of range(-9, 9)) for (const c of range(-9, 9)) for (const d of range(-9, 9)) n += X.kept([a, b, c, d]) && Math.hypot(...X.place([a, b, c, d])) <= 5;
  assert.equal(all.filter((m) => Math.hypot(...X.place(m)) <= 5).length, n);
  let five = [2, -1, 3, 5];
  for (let i = 0; i < 5; i++) five = X.fifth(five);
  assert.deepEqual(five, [2, -1, 3, 5]);
  close(Math.hypot(...X.place([1, 0, 1, 0]), ...X.twin([1, 0, 1, 0])), Math.sqrt(3));
}

// the tables modulo 5
{
  const mod = (x) => ((x % 5) + 5) % 5, mul = (A, B) => [0, 1].map((i) => [0, 1].map((j) => mod(A[i][0] * B[0][j] + A[i][1] * B[1][j])));
  const F = [[[0, 0], [0, 2]], [[2, 0], [0, 0]], [[1, 2], [3, 1]], [[1, 3], [2, 1]]];
  F.forEach((A, i) => F.forEach((B, j) => assert.equal(mul(A, B).flat().every((x) => !x), i !== j && i >> 1 === j >> 1)));
  // no short chain is nothing
  const c = Math.acos(1 / Math.sqrt(5)), g = [X.name([1, 0, 0], c), X.name([1, 0, 0], -c), X.name([0, 1, 0], c), X.name([0, 1, 0], -c)];
  close(Math.cos(2 * c), -0.6);
  let words = [[[1, 0, 0, 0], -1]];
  for (let l = 1; l <= 8; l++) {
    words = words.flatMap(([q, e]) => g.map((x, i) => [X.follow(q, x), i]).filter(([, i]) => e < 0 || (i ^ 1) !== e));
    for (const [q] of words) assert(Math.abs(q[0]) < 1 - 1e-9);
  }
}
