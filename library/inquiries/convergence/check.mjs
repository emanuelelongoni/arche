// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);

// phones: adding goes wrong, the other rule is right in whatever order
const run = (rule, seed, n) => {
  const r = X.dice(seed), s = X.fresh(), box = [];
  for (let i = 0; i < 3; i++) X.buy(s, i);
  for (let k = 0; k < n; k++) {
    const from = Math.floor(r() * 3), to = (from + 1 + Math.floor(r() * 2)) % 3;
    box.push({ to, body: [...s.seen[from]] });
    X.deliver(s, rule, box[Math.floor(r() * box.length)]);
  }
  for (const f of X.range(3)) for (const t of X.range(3)) if (f !== t) X.deliver(s, rule, { to: t, body: [...s.seen[f]] });
  return X.shown(s);
};
for (let seed = 1; seed < 200; seed++) assert.deepEqual(run("other", seed, 20), [3, 3, 3]);
// adding, each presses once: no sequence of up to 7 messages makes all three show 3
let states = new Map([["100 010 001", [[1, 0, 0], [0, 1, 0], [0, 0, 1]]]]);
for (let k = 0; k < 7; k++) {
  const next = new Map();
  for (const v of states.values()) for (const f of [0, 1, 2]) for (const t of [0, 1, 2]) if (f !== t) {
    const w = v.map((x, i) => (i === t ? x.map((a, j) => a + v[f][j]) : x)), n = w.map((x) => x[0] + x[1] + x[2]);
    assert(!n.every((x) => x === 3));
    if (n.every((x) => x <= 3)) next.set(w.map((x) => x.join("")).join(" "), w);
  }
  states = next;
}
// four phones: four calls are enough, three are not
const pairs = X.range(4).flatMap((a) => X.range(4).filter((b) => b > a).map((b) => [a, b]));
const call = (v, [a, b]) => v.map((x, i) => (i === a || i === b ? v[a] | v[b] : x));
let knows = [[1, 2, 4, 8]], best = [];
for (let k = 1; k <= 4; k++) (knows = knows.flatMap((v) => pairs.map((p) => call(v, p)))), best.push(Math.max(...knows.map((v) => v.filter((x) => x === 15).length)));
assert.deepEqual(best, [0, 0, 2, 4]);

// the share of the numbers that begin with 1
for (const n of [1, 9, 10, 57, 199, 2345]) assert.equal(X.ones(n), X.range(n, 1).filter(X.begins).length);
for (let k = 1; k < 8; k++) assert.equal(X.ones(10 ** k - 1) * 9, 10 ** k - 1);
near(X.share(2e9 - 1), 5 / 9, 1e-8);
{
  let m = 0, one = 0, all = 0;
  const at = {};
  for (let n = 1; n <= 1e6; n++) {
    m += X.share(n);
    at[n] = m;
    all += 1 / n;
    if (X.begins(n)) one += 1 / n;
  }
  near((at[2e5] - at[1e5]) / 1e5, 1 - (8 / 9) * Math.log(2), 1e-4);
  near((at[1e6] - at[5e5]) / 5e5, (2 / 9) * Math.log(2), 1e-4);
  near(1 - (8 / 9) * Math.log(2), 0.384, 5e-4);
  near((2 / 9) * Math.log(2), 0.154, 5e-4);
  near(one / all, Math.log10(2), 0.05);
  assert(Math.abs(one - 6 * Math.log(2)) < 10 / 9 + 1 && Math.abs(all - 6 * Math.LN10) < 10 / 9);
}
near(Math.log10(10 / 9), 0.046, 5e-4);

// votes: what the piece calls possible
const none = X.sets.map(() => null), say = (o) => none.map((_, i) => o[i] ?? null);
assert.deepEqual(X.left(none, 4), [1]);
assert(!X.fits(say({ 0: 1, 1: 1, 2: 0 })));
assert(!X.fits(say({ 5: 1, 6: 1 })));
assert(!X.fits(say({ 0: 1, 6: 1 })));
assert(X.fits(say({ 0: 0, 1: 0, 2: 0, 3: 1, 6: 1 })));
{
  // each pattern occurs again and again, here between 40000 and 1000000
  const later = new Set(X.range(960000, 40001).filter((n) => X.sets[5][1](n) || n < 2.5e5).map((n) => X.sets.map(([, f]) => +f(n)).join("")));
  for (const p of X.patterns) assert(later.has(p), p);
  for (const p of later) assert(X.patterns.includes(p), p);
}

// two numbers
for (const [a, b] of [[1, 1], [3, 7], [7, 3], [10, 10]]) {
  let c = 0;
  for (let m = 1; m <= a; m++) for (let n = 1; n <= b; n++) c += m < n;
  near(X.chance(a, b), c / (a * b));
}
assert(X.chance(1000, 1e6) > 0.999 && X.chance(1e6, 1000) < 0.001);
{ const r = X.rounds(1000, 1000, 1000, X.dice(1)); assert.equal(r.ada + r.ben + r.same, 1000); assert(Math.abs(r.ada - r.ben) < 150); }

// sums: there is a way for each colouring, among the numbers up to 100
for (const [id, [, f]] of Object.entries(X.colourings)) {
  let found = null;
  const ok = (xs) => X.oneColour(f, xs);
  const grow = (xs) => {
    if (xs.length === 4) return (found = xs);
    for (let n = (xs.at(-1) ?? 0) + 1; n <= 100 && !found; n++) if (ok([...xs, n])) grow([...xs, n]);
  };
  grow([]);
  assert(found, id);
}
assert.equal(X.sums([1, 2, 3, 4]).length, 15);
for (let x = 1; x < 5000; x++) assert.notEqual(X.colourings.length[1](x), X.colourings.length[1](2 * x));

// the field: the last walker visits each post once; what is taken away is a column or finitely many posts of each column
const went = X.range(5050).map((k) => X.walkers.all[1](k).join());
assert.equal(new Set(went).size, 5050);
for (const c of X.range(20, 1)) for (const h of X.range(20, 1)) assert(went.includes([c, h].join()));
for (const [id, [, step, gone]] of Object.entries(X.walkers)) {
  const out = X.range(5000).filter((k) => gone(step(k))).length;
  assert(id === "all" ? out > 90 : out === 5000, id);
}
