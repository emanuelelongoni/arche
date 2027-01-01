// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 11;
const rnd = (n) => (seed = (seed * 48271) % 2147483647) % n;
const range = (n) => Array.from({ length: n }, (_, i) => i);
const fact = (n) => (n ? BigInt(n) * fact(n - 1) : 1n);

// three wheels: the rules that go through everything
{
  const m = X.three;
  let all = 0;
  for (let r = 0; r < 128; r++) {
    const l = range(7).map((i) => (r >> i) & 1), move = [l.slice(0, 1), l.slice(1, 3), l.slice(3)];
    const full = X.way(m, move, [0, 0, 0]).length === 8, odd = move.every((x) => x.reduce((s, y) => s + y) % 2 === 1);
    assert.equal(full, odd);
    all += full;
  }
  assert.equal(all, 16);
}
// moves form a group; one more wheel stands still; rounds
for (const m of [X.four, [3, 2, 2], [2, 2, 2, 2]]) for (let go = 0; go < 40; go++) {
  const x = X.chance(m, rnd), y = X.chance(m, rnd), both = X.after(m, x, y);
  for (let n = 0; n < X.size(m); n++) {
    const a = X.setting(m, n);
    assert.deepEqual(X.press(m, both, a), X.press(m, y, X.press(m, x, a)));
    assert.deepEqual(X.press(m, X.undo(m, x), X.press(m, x, a)), a);
  }
  let list = range(2 ** m.length).map(() => X.chance(m, rnd));
  for (let k = 1; k <= m.length; k++) {
    list = range(list.length / 2).map((i) => X.remainder(m, list[2 * i], list[2 * i + 1]));
    assert(list.every((z) => X.turns(z).slice(0, k).every((t) => !t)));
  }
  assert.equal(list.length, 1);
}
// the sentence counts only the wheels above the first one that turns
{
  const e = [[0], [0, 0], Array(6).fill(0), Array(12).fill(0)], a = structuredClone(e), b = structuredClone(e);
  a[0][0] = 1;
  b[1][1] = 1;
  const list = range(8).map((i) => (i ? e : X.remainder(X.four, a, b)));
  assert.deepEqual(X.turns(list[0]), [false, true, false, false]);
  assert.match(X.roundWords(1, list), /The first wheel stands still/);
}
// k - 1 rounds do not suffice for k wheels of size 2: the construction of the last chapter, for k = 2 and 3
{
  const flip = (k) => range(k).map((i) => range(2 ** i).map(() => (i ? 0 : 1)));
  const lower = (x) => [[0], ...x.map((r) => [...r.map(() => 0), ...r])];
  const m = (k) => range(k).map(() => 2);
  const top0 = (z) => z.slice(1).map((r) => r.slice(0, r.length / 2));
  for (const x of [[[1]], [[1], [0, 1]], [[0], [1, 0]]]) {
    const k = x.length + 1, z = X.remainder(m(k), flip(k), lower(x));
    assert.deepEqual(top0(z), x);
    assert.equal(z[0][0], 0);
  }
}
// plans
{
  const e = range(8), seen = new Set();
  let plans = [e];
  for (const [from, half] of [[0, 4], [0, 2], [4, 2], [0, 1], [2, 1], [4, 1], [6, 1]]) plans = plans.flatMap((p) => [p, X.flip(p, from, half)]);
  plans.forEach((p) => (seen.add(p.join()), assert(X.samePlan(p, e))));
  assert.equal(seen.size, 128);
  assert.equal(40320 / 128, 315);
}
for (const [p, k] of [[2, 1], [2, 3], [2, 5], [3, 2], [3, 3], [5, 2]]) {
  let f = fact(p ** k), n = 0;
  while (f % BigInt(p) === 0n) (f /= BigInt(p)), n++;
  assert.equal(n, (p ** k - 1) / (p - 1));
}
// the four books: 24 settings, and every rearrangement is a move
{
  assert.equal(new Set(range(24).map((n) => X.fromDigits(X.setting(X.four, n)).join())).size, 24);
  for (let h = 0; h < 24; h++) {
    const g = X.fromDigits(X.setting(X.four, h)), by = range(4).map(() => new Map());
    for (let n = 0; n < 24; n++) {
      const a = X.setting(X.four, n), b = X.digits(X.mul(g, X.fromDigits(a)));
      a.forEach((x, i) => {
        const key = a.slice(0, i).join(), d = (b[i] - x + X.four[i]) % X.four[i];
        assert(!by[i].has(key) || by[i].get(key) === d);
        by[i].set(key, d);
      });
    }
  }
}
// five books
for (let n = 0; n < 7; n++) assert.deepEqual(X.play(X.chosen([0, 1, 2], n)), X.ring([0, 1, 2]));
assert.deepEqual(X.parts([0, 1, 2]), [[2, 0, 3], [1, 0, 4]]);
// the lock is the group of x -> 2^a (x + b)
{
  const f = ([a, b]) => range(5).map((x) => (2 ** a * (x + b)) % 5), m = X.lock;
  assert.equal(new Set(range(20).map((n) => f(X.setting(m, n)).join())).size, 20);
  for (let n = 0; n < 20; n++) {
    const s = X.setting(m, n);
    assert.deepEqual(f(X.press(m, X.A, s)), f(s).map((x) => (2 * x) % 5));
    assert.deepEqual(f(X.press(m, X.B, s)), f(s).map((x) => (x + 1) % 5));
  }
  assert.deepEqual(X.press(m, X.B, X.press(m, X.A, [3, 4])), [0, 0]);
  assert.deepEqual(X.remainder(m, X.A, X.B), X.after(m, X.B, X.B));
}
// the machine that forgets
{
  let s = 0, p = [0, 0];
  for (let i = 0; i < 500; i++) {
    const key = "ttr"[rnd(3)];
    s = X.machine(s, key);
    p = X.partsOf(p, key);
    assert.equal(s, p[0] === p[1] ? 0 : 1);
  }
}
// no move of wheels with the sizes 2, 3, 5 needs more than 30 times
for (const m of [[2, 3, 5], [5, 3, 2], [3, 5, 2]]) for (let go = 0; go < 60; go++) {
  const x = X.chance(m, rnd);
  for (let n = 0; n < 30; n++) assert.equal(30 % X.way(m, x, X.setting(m, n)).length, 0);
}
// sizes of groups below 100 with three different primes, one of them 2
const primes = (n) => range(n + 1).filter((p) => p > 1 && n % p === 0 && range(p).every((d) => d < 2 || p % d));
assert.deepEqual(range(100).filter((n) => n && primes(n).length > 2), [30, 42, 60, 66, 70, 78, 84, 90]);
assert(49487367289 / 49910531351 > 0.99);
// three books: t1 exchanges the places 1, 2, t2 carries each book on; h exchanges 2 and 3
{
  const t1 = [1, 0, 2], t2 = [1, 2, 0], h = [0, 2, 1], p = (n) => (n ? X.mul(t2, p(n - 1)) : [0, 1, 2]);
  for (const a of range(3)) {
    assert.deepEqual(X.mul(h, p(a)), X.mul(t1, p((a + 1) % 3)));
    assert.deepEqual(X.mul(h, X.mul(t1, p(a))), p((a + 2) % 3));
  }
}
// every machine: a state that is certainly wrong, and its two parts
for (let go = 0; go < 300; go++) {
  const n = 2 + rnd(4), keys = range(3).map(() => (rnd(2) ? range(n).map(() => rnd(n)) : range(n).sort(() => rnd(3) - 1)));
  let s = 0, g = range(n), r = 1;
  for (let i = 0; i < 60; i++) {
    const f = keys[rnd(3)], step = X.wrongStep(f, g[r]);
    s = f[s];
    if (step.turn) g = X.mul(f, g);
    else r = g.indexOf(step.set);
    assert.notEqual(g[r], s);
  }
}
// plans: an exchange of two matches is found out in the second round
assert(!X.samePlan([0, 1, 2, 3, 4, 5, 6, 7], [4, 5, 2, 3, 0, 1, 6, 7]));
console.log("ok");
