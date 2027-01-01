// Tests the mathematics of the pieces and, by calculation, the claims of the text that a computer can test.
import assert from "node:assert/strict";
import * as X from "./math.js";

const { range, mod, gcd } = X;
let seed = 11;
const any = (n) => (seed = (seed * 48271) % 2147483647) % n;

// six columns: which lifts fit
assert.deepEqual([...X.hidden].sort(), range(6));
for (const a of range(6)) for (const l of range(25)) {
  const balls = (t, up) => range(6).map((k) => mod(2 * mod(k - t, 6) * a + up, 12)).join();
  assert.equal(X.fits(a, 1, l - 12), balls(1, l - 12) === balls(0, 0));
  assert.equal(X.fits(a, 0, l - 12), balls(0, l - 12) === balls(0, 0));
}
// pure turns, the heights from the side
assert.deepEqual(range(6).map((a) => X.common(a, 6)), [6, 1, 2, 3, 2, 1]);
for (const m of range(24).slice(1)) for (const a of range(m)) {
  const g = X.common(a, m), pure = range(m).filter((k) => X.motion(m, a, k).lift === 0);
  assert.equal(pure.length, g);
  assert.deepEqual(X.heights(m, a, 3), range((3 * m) / g + 1).map((i) => i * g));
  for (const k of range(m).slice(1)) {
    const { times, up, lift } = X.motion(m, a, k);
    assert(Number.isInteger(up) && mod(times * k, m) === 0 && range(times).slice(1).every((t) => mod(t * k, m)));
    assert.equal(up === 0, lift === 0);
  }
  // matching: x goes to v y + n e, and e to e
  for (const b of range(m)) {
    const law = range(m).some((v) => gcd(v, m) === 1 && mod(v * b - a, m) === 0);
    assert.equal(law, g === X.common(b, m));
  }
}
assert(range(6).filter((v) => gcd(v, 6) === 1).join() === "1,5" && range(8).filter((v) => gcd(v, 8) === 1).join() === "1,3,5,7");

// ten ones are one ten
const usual = range(10), best = [0, 1, 2, 3, 4, 5, -4, -3, -2, -1];
assert.equal(X.carries(usual), 45);
assert.equal(X.carries(best), 25);
for (let i = 0; i < 4000; i++) {
  const s = range(10).map((d) => d + 10 * (any(5) - 2));
  assert(X.carries(s) >= 25);
  assert.equal(range(10).reduce((t, k) => t + X.carry(s, 1, k), 0), s[1]);
}
for (const b of [2, 3, 5, 8]) {
  let least = Infinity;
  const go = (s) => (s.length === b ? (least = Math.min(least, X.carries(s))) : range(5).forEach((j) => go([...s, s.length + b * (j - 2)])));
  if (b < 6) go([]);
  else least = X.carries(range(b).map((d) => (d > b / 2 ? d - b : d)));
  assert.equal(least, Math.floor((b * b) / 4));
}
for (const p of range(10)) assert.deepEqual([p, X.next(p, p), X.next(X.next(p, p), p), X.next(p + 10, p)], [p, p - 10, p + 10, p]);

// a table from choices: both rules, and n f is free by adding up the rows
for (let i = 0; i < 300; i++) {
  const m = 2 + any(7), a = any(9), t = range(m).map(() => any(9) - 4), f = (c, d) => X.over(t, a, c % m, d % m);
  const row = range(m).map((c) => range(m).reduce((s, u) => s + f(c, u), 0));
  for (const c of range(m)) for (const d of range(m)) {
    assert.equal(f(c, d), f(d, c));
    assert.equal(m * f(c, d), row[c] + row[d] - row[(c + d) % m]);
    for (const u of range(m)) assert.equal(f(c, d) + f(c + d, u), f(d, u) + f(c, d + u));
  }
}
// the clock with 36 hours
assert(range(4).every((i) => (9 * i) % 4 === i) && (4 * 28) % 36 === 4 && mod(1 - 28, 36) === 9);
for (const k of range(4)) assert(range(4).reduce((s, u) => s + k + u - ((k + u) % 4), 0) === 4 * k && mod(4 * 28 * k - 4 * k, 36) === 0 && mod(k - 28 * k - 9 * k, 36) === 0);

// two ninths
for (let i = 0; i < 3000; i++) {
  const n = 2 + any(13), a = any(3) ? 0 : any(n), t = range(n).map(() => (any(6) ? 0 : any(5) - 2)), b = X.bad(t, a);
  if (9 * b < 2 * n * n) {
    const v = X.vote(t, a);
    assert(v.every((x) => 3 * x[1] > 2 * n));
    assert.equal(X.bad(v.map((x) => x[0]), a), 0);
    assert.equal(gcd(a, n) % n, 0);
  }
  for (const c of range(n)) {
    const same = range(n).flatMap((u) => range(n).filter((w) => X.opinion(t, a, c, u) === X.opinion(t, a, c, w))).length;
    assert(same >= n * n - 2 * b);
  }
  X.voteWords(t, a);
  assert(!/much than|less as/.test(X.shareWords(t, a)));
}
{ // -1, 0, 1 for three places: as screws, the choice over place 2 is 2x - e
  const t = [0, 0, -1];
  assert.equal(X.bad(t, 1), 2);
  assert.deepEqual([0, 1, 2].map((c) => X.poll(t, 1, c)[1]), [3, 2, 2]);
  assert.deepEqual(X.vote(t, 1).map((x) => x[0]), t);
}
{ // the same heights again and again in a flat column with 24 places
  const t = range(24).map((i) => [0, 1, -1][i % 3]);
  assert.equal(X.bad(t, 0), 128);
  assert.equal(9 * 128, 2 * 576);
  assert.deepEqual(X.vote(t, 0).map((x) => x[0]), t);
  assert(X.vote(t, 0).every((x) => x[1] >= 16 && !x[2]));
  const tied = range(24).map((i) => i % 2);
  assert.deepEqual(X.vote(t, 0).map((x) => x[1]), range(24).map((i) => (i % 3 ? 16 : 24)));
  // ties: the smallest offset wins, and then the opinion that is read first
  assert.deepEqual(X.poll(tied, 0, 1), [1, 12, true]);
  assert.deepEqual(X.poll(range(24).map((i) => +(i % 3 > 0)), 0, 1), [0, 8, true]);
  assert(/equally frequent/.test(X.voteWords(tied, 0)) && !/equally frequent/.test(X.voteWords(t, 0)));
}
assert(9 * 22 < 200 && 9 * 23 > 200);
{ // pairs of digits: base four, and the hexagon
  const inside = (s) => {
    const all = new Set(s.map(String));
    return s.reduce((n, [a, b]) => n + s.filter(([c, d]) => all.has(String([a + c, b + d]))).length, 0);
  };
  const four = [-1, 0, 1, 2].flatMap((x) => [-1, 0, 1, 2].map((y) => [x, y]));
  const other = four.map((p) => (String(p) === "2,-1" ? [-2, -1] : String(p) === "-1,2" ? [-1, -2] : p));
  assert.equal(new Set(other.map((p) => String(p.map((x) => mod(x, 4))))).size, 16);
  assert.deepEqual([inside(four), inside(other)], [144, 150]);
  const b = 20, size = ([x, y]) => x * x + x * y + y * y;
  const hexagon = range(b).flatMap((x) => range(b).map((y) => [-b, 0, b].flatMap((i) => [-b, 0, b].map((j) => [x + i, y + j])).reduce((p, q) => (size(q) < size(p) ? q : p))));
  assert(Math.abs(inside(hexagon) / b ** 4 - 7 / 12) < 0.002);
}

// ribbons: all sets of motions give seven kinds
{
  const names = Object.keys(X.moves), found = new Set();
  for (const s of range(32)) {
    const l = names.filter((_, i) => (s >> i) & 1);
    found.add(X.kind(l).n);
    X.ribbonWords(l, found);
  }
  assert.equal(found.size, 7);
  assert.equal(X.kind([]).n, 0);
  assert.equal(X.kind(["upright", "turn"]).n, 5);
  assert.equal(X.kind(["upright", "beside"]).n, 6);
  assert(X.kind(["long", "glide"]).half);
}

// halving
for (const [, gift] of X.lists) for (const n of range(X.DAYS + 1)) {
  const D = range(n).reduce((s, i) => s + gift(i + 1) * 2 ** i, 0);
  for (const b of range(700)) assert.equal(X.game(b - 350, gift, n).length === n + 1, mod(b - 350 + D, 2 ** n) === 0);
}
assert.equal(X.game(-3, X.lists[0][1], 40).length, 41);
assert.equal(X.game(1, X.lists[2][1], 40).length, 41);
for (const b of range(4001)) assert(X.game(b - 2000, X.lists[1][1], 40).length < 41);
for (const l of X.lists) for (const b of range(9000)) {
  // for the lists that are known to stay constant: who is told that nothing changes any more lasts for ever, and nobody else does; for the others nothing is said
  const ever = X.game(b - 4500, l[1], 60).length === 61, words = X.gameWords(b - 4500, l);
  if (l[2] === undefined) assert(!/any more/.test(words));
  else assert.equal(/any more/.test(words), ever);
}
assert(/How will/.test(X.gameWords(-1365, X.lists[1])));
// the group of the game: 2 x_k = x_(k-1) + d_k e, in heights times 2^(k-1)
for (const [, gift] of X.lists) for (const k of range(20).slice(1)) {
  const D = (n) => range(n).reduce((s, i) => s + gift(i + 1) * 2 ** i, 0);
  assert.equal(D(k), D(k - 1) + gift(k) * 2 ** (k - 1));
}
// groups match exactly if the numbers of pure turns are equal; octagon and star
for (const m of range(30).slice(1)) for (const a of range(m)) for (const b of range(m)) assert.equal(range(m).some((v) => gcd(v, m) === 1 && mod(v * b - a, m) === 0), X.common(a, m) === X.common(b, m));
assert.deepEqual([1, 3, 5, 7].map((a) => X.higher(8, a)), [1, 3, 5, 7]);

// the problems at the end: helix, fifths and gear
assert.equal(range(19).slice(1).find((k) => (5 * k) % 18 === 0), 18);
assert.equal((5 * 11) % 18, 1);
assert(12 * 7 === 84 && 84 / 12 === 7 && gcd(7, 12) === 1);
for (const m of range(9).slice(2)) for (const n of range(9).slice(2)) {
  const free = range(n).some((k) => mod(1 + m * k, n) === 0);
  assert.equal(free, gcd(m, n) === 1);
}
for (const m of [6, 8]) for (const a of range(m)) for (const k of range(m)) X.motionWords(m, a, k);
for (const a of range(6)) for (const l of range(25)) for (const t of [0, 1]) X.columnWords(a, t, l - 12);
console.log("ok");
