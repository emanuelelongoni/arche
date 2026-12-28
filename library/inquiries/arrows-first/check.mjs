// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, count, product, beside, ring, path, star, same } = X;
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const net = (n, p = 0.5) => ({ n, lines: range(n).flatMap((a) => range(a).filter(() => rnd() < p).map((b) => [b, a])) });
const loops = (n) => ({ n, lines: [...net(n).lines, ...range(n).filter(() => rnd() < 0.5).map((a) => [a, a])] });
const degrees = (G) => X.table(G).map((r) => r.filter(Boolean).length);
const four = X.kinds(4), upTo4 = [1, 2, 3, 4].flatMap(X.kinds);

// the box: eleven nets, sums of powers, the star decides
{
  assert.equal(four.length, 11);
  assert.deepEqual(four.map((G) => count(star(3), G)).sort((a, b) => a - b), [0, 2, 4, 10, 18, 24, 30, 32, 44, 70, 108]);
  assert(["point", "line", "hook", "triangle", "square"].every((k) => new Set(four.map((G) => count(X.tests[k], G))).size < 11));
  for (const G of four) for (const k of range(5)) assert.equal(count(star(k), G), degrees(G).reduce((s, d) => s + d ** k, 0));
  const loose = beside(ring(3), path(1));
  assert.deepEqual([count(path(3), loose), count(path(3), star(3)), count(star(3), loose), count(star(3), star(3))], [12, 12, 24, 30]);
  const two = beside(ring(3), ring(3));
  for (const T of [path(4), star(4), { n: 6, lines: [[0, 1], [1, 2], [1, 3], [3, 4], [3, 5]] }]) for (const G of [ring(6), two]) assert.equal(count(T, G), 6 * 2 ** T.lines.length);
  assert.deepEqual([count(ring(3), two), count(ring(3), ring(6))], [12, 0]);
}
// groupings: the sum of the faithful maps, with and without loops
for (let k = 0; k < 60; k++) {
  const T = net(1 + int(4)), G = net(1 + int(5));
  assert.equal(count(T, G), X.loose(T).reduce((s, g) => s + count(X.grouped(T, g), G, true), 0));
  const L = loops(1 + int(4)), H = loops(1 + int(4));
  assert.equal(count(L, H), X.groupings(L.n).reduce((s, g) => s + count(X.grouped(L, g), H, true), 0));
}
// the numbers of the small tests tell all nets with at most four points apart
{
  const keys = upTo4.map((G) => upTo4.map((T) => count(T, G)).join());
  assert.equal(new Set(keys).size, upTo4.length);
  const out = upTo4.map((G) => upTo4.map((K) => count(G, K)).join());
  assert.equal(new Set(out).size, upTo4.length);
}
// products
for (let k = 0; k < 40; k++) {
  const T = net(1 + int(4)), G = net(1 + int(4)), H = net(1 + int(3));
  assert.equal(count(T, product(G, H)), count(T, G) * count(T, H));
}
{
  const three = [1, 2, 3].flatMap(X.kinds);
  for (const A of three) for (const B of three) assert.equal(same(product(A, A), product(B, B)), A === B);
  const rings = (G) => { const P = product(G, path(2)), left = new Set(range(P.n)), out = []; while (left.size) { const r = X.round(P, [...left][0]); r.forEach((v) => left.delete(v)); out.push(r.length); } return out.join(); };
  for (let n = 3; n < 10; n++) assert.equal(rings(ring(n)), n % 2 ? `${2 * n}` : `${n},${n}`);
  assert.equal(rings(beside(ring(3), ring(3))), "6,6");
  const odd = (T) => count(T, path(2)) === 0;
  for (const T of upTo4) if (!odd(T)) assert.equal(count(T, ring(6)), count(T, beside(ring(3), ring(3))));
}
// who answers
{
  const A = { three: ring(3), apart: { n: 2, lines: [[0, 1], [1, 1]] }, closed: { n: 2, lines: [[0, 0], [1, 1]] }, steps: path(4), fire: { n: 3, lines: [[0, 1], [1, 2], [0, 0], [1, 1], [2, 2]] } };
  for (const [k, G] of Object.entries(A)) for (const T of upTo4) assert.equal(X.questions[k].f(T), count(T, G), k);
  assert.equal(X.questions.all.f(path(1)), 0);
  assert.equal(X.questions.all.f(ring(3)), 6);
}
// the dictionaries: all translate walks to walks, only the third fits together
{
  const h = X.table(X.into), g = X.table(X.from), hooks = X.maps(path(3), X.from), parts = [[0], [1], [2], [0, 1], [1, 2]];
  const bad = {};
  for (const [k, t] of Object.entries(X.translators)) {
    for (const x of hooks) { const y = t(x); assert(h[y[0]][y[1]] && h[y[1]][y[2]]); }
    for (const a of range(4)) for (const b of range(4)) if (g[a][b]) { const y = t([a, b]); assert(h[y[0]][y[1]]); }
    bad[k] = hooks.filter((x) => parts.some((p) => String(p.map((i) => t(x)[i])) !== String(t(p.map((i) => x[i]))))).map((x) => x.join(""));
  }
  assert.deepEqual([bad.first.includes("012"), bad.second, bad.third], [true, ["101", "202", "303"], []]);
  assert.deepEqual(range(4).map((v) => X.translators.third([v])[0] + 1), [3, 5, 4, 5]);
}
// worlds
{
  const tell = (i, m, e) => { const w = X.world(m, e); return String(X.solutions(X.pairs[i].of[0], w)) !== String(X.solutions(X.pairs[i].of[1], w)); };
  const first = (i, e) => range(40).map((m) => m + 1).find((m) => tell(i, m, e));
  assert.deepEqual([first(0, false), first(1, false), first(2, false), first(3, false), first(4, false), first(3, true), first(4, true)], [4, 4, 5, undefined, undefined, 2, undefined]);
}
// colours and trees
{
  const stable = (nets) => { let c = nets.map((G) => Array(G.n).fill(0)); for (let r = 0; r < 6; r++) c = X.finer(nets, c); return X.alike(c); };
  const trees = [path(1), path(2), path(3), path(4), star(3), path(5), star(4), { n: 5, lines: [[0, 1], [1, 2], [2, 3], [1, 4]] }];
  const sixes = range(60).map(() => net(5, 0.5));
  for (const G of sixes) for (const H of sixes) if (stable([G, H])) for (const T of trees) assert.equal(count(T, G), count(T, H));
  assert(stable([ring(6), beside(ring(3), ring(3))]));
  // the other direction: on all nets with at most five points the trees with at most six points separate whatever the colours separate
  const grow = (l) => l.flatMap((T) => range(T.n).map((v) => ({ n: T.n + 1, lines: [...T.lines, [v, T.n]] }))).reduce((o, T) => (o.some((S) => same(S, T)) ? o : [...o, T]), []);
  const all = [[path(1)]]; while (all.length < 6) all.push(grow(all.at(-1)));
  assert.deepEqual(all.map((l) => l.length), [1, 1, 1, 2, 3, 6]);
  const few = [...upTo4, ...X.kinds(5)], see = few.map((G) => all.flat().map((T) => count(T, G)).join());
  for (const i of range(few.length)) for (const j of range(i)) assert.equal(see[i] === see[j], stable([few[i], few[j]]));
}
// the two groups with 27 elements
{
  const all = range(27).map((k) => [Math.floor(k / 9), Math.floor(k / 3) % 3, k % 3]);
  const plain = (x, y) => x.map((a, i) => (a + y[i]) % 3), twist = (x, y) => [(x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3];
  for (const [m, pairs] of [[plain, 729], [twist, 297]]) {
    for (const x of all) assert.equal(String(m(m(x, x), x)), "0,0,0");
    for (const x of all) for (const y of all) for (const z of all) assert.equal(String(m(m(x, y), z)), String(m(x, m(y, z))));
    assert.equal(all.flatMap((x) => all.filter((y) => String(m(x, y)) === String(m(y, x)))).length, pairs);
  }
}
// the problems
{
  for (let k = 0; k < 40; k++) {
    const G = net(5), T = net(1 + int(4));
    assert.equal(range(5).reduce((s, v) => s + count(T, X.without(G, v), true), 0), (5 - T.n) * count(T, G, true));
    assert.equal(range(5).reduce((s, v) => s + X.without(G, v).lines.length, 0) / 3, G.lines.length);
  }
  const gcd = (a, b) => (b ? gcd(b, a % b) : a), see = (l) => range(400).map((m) => l.reduce((s, n) => s * gcd(m + 1, n), 1)).join();
  assert.equal(see([4, 6, 10]), see([2, 2, 60]));
  assert.notEqual(see([4, 4]), see([2, 8]));
}
console.log("arrows-first: all right");
