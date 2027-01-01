// Tests the mathematics of the pieces and, by calculation, the claims of the text that a computer can test.
import assert from "node:assert/strict";
import * as X from "./math.js";

const { range, bits, allRows, kinds } = X;
let seed = 7;
const any = (n) => (seed = (seed * 48271) % 2147483647) % n;
const all3 = range(256).map((x) => bits(8, x));
const keep = (f, l) => X.triples(l).every((t) => l.some((r) => r.join() === X.apply(f, t).join()));

// the four piles: the rules by counting, and those that always work
for (const b of X.boxes) {
  const s = X.solutions(b.cards, 6), rows = b.show.map(X.row);
  assert(rows.every((r) => b.cards.every((c) => X.content(c, r))));
  const always = range(16).map((x) => bits(4, x)).filter((r) => X.triples(s).every((t) => b.cards.every((c) => X.content(c, X.count(r, t)))));
  if (b.good) assert(always.some((r) => r.join("") === b.good));
  else assert.equal(range(16).filter((x) => b.cards.every((c) => X.content(c, X.count(bits(4, x), rows)))).length, 0);
}
// at the beginning no pile is content with the rule "never", and in the third pile only one rule works
for (const b of X.boxes) assert(!b.cards.every((c) => X.content(c, [0, 0, 0, 0, 0, 0])));
assert.equal(range(16).filter((x) => X.boxes[2].cards.every((c) => X.content(c, X.count(bits(4, x), X.boxes[2].show.map(X.row))))).join(), "1");

// every set of pairs is kept by the vote; even and odd by x + y + z; "exactly one" by no rule that counts
const vote = X.good[4][1], add = X.good[5][1], both = X.good[2][1], either = X.good[3][1];
for (const s of range(16)) {
  const l = allRows(2).filter((_, i) => (s >> i) & 1);
  if (l.length) assert(keep(vote, l));
}
assert(!X.broken(add, "even") && !X.broken(add, "odd"));

// what must burn: the darkest solution against all solutions
for (let k = 0; k < 200; k++) {
  const cards = X.conclude(8, any), s = allRows(8).filter((r) => cards.every((c) => X.happy(c, r)));
  assert.deepEqual(X.darkest(cards, 8), range(8).map((i) => +s.every((r) => r[i])));
  const on = bits(8, any(256)), above = s.filter((r) => r.every((x, i) => x >= on[i]));
  assert.equal(!!X.darkest(cards, 8, on), above.length > 0);
}
// the shape of the cards that "both" keeps, for all sets of rows of three lamps
for (const s of range(256)) {
  const l = allRows(3).filter((_, i) => (s >> i) & 1);
  if (l.length && !keep(both, l)) continue;
  const cards = [];
  for (const a of allRows(3)) {
    const over = l.filter((r) => r.every((x, i) => x >= a[i]));
    if (!over.length) cards.push((r) => !r.every((x, i) => x >= a[i]));
    for (const b of range(3)) if (!a[b] && over.every((r) => r[b])) cards.push((r) => !r.every((x, i) => x >= a[i]) || r[b]);
  }
  assert.deepEqual(allRows(3).filter((r) => cards.every((c) => c(r))), l);
}

// the hours: with all conclusions nobody ever gets stuck, whatever is chosen; with the wishes alone one can
for (const w of X.days) {
  const d = X.shortest(X.bounds(w)), d0 = X.bounds(w);
  range(6).forEach((i) => assert.equal(d[i][i], 0));
  let stuck = 0;
  for (let k = 0; k < 400; k++) for (const e of [d, d0]) {
    const t = X.people.map(() => null), order = range(5).sort(() => any(3) - 1);
    let ok = true;
    for (const j of order) {
      const v = X.hours.filter((h) => X.allowed(e, t, j, h));
      if (!v.length) {
        ok = false;
        break;
      }
      t[j] = v[any(v.length)];
    }
    if (e === d) assert(ok);
    else if (!ok) stuck++;
    if (ok) assert(w.every(([i, j, lo, hi]) => t[j] - t[i] >= lo && t[j] - t[i] <= hi));
  }
  assert(stuck > 100, `${stuck}`);
}

// odd sums: the number doubles, and the list for one more card
for (let k = 0; k < 200; k++) {
  const s = X.secret(any);
  assert.equal(new Set(s).size, 8);
  for (let i = 0; i < 20; i++) assert(s.includes(s[any(8)] ^ s[any(8)] ^ s[any(8)]));
}
const parity = (x) => bits(8, x).reduce((a, b) => a ^ b, 0);
for (let k = 0; k < 300; k++) {
  let l = [0, ...range(6).map((i) => 1 << i)], s = range(64);
  for (let c = 0; c < 6 && l.length; c++) {
    const m = 1 + any(63), want = any(2), p = l.filter((x) => parity(x & m) === want), q = l.filter((x) => parity(x & m) !== want);
    l = !p.length ? [] : !q.length ? l : [...p, ...q.slice(1).map((x) => p[0] ^ q[0] ^ x)];
    s = s.filter((x) => parity(x & m) === want);
    assert.deepEqual(X.spread(l).sort((a, b) => a - b), s);
    if (s.length) assert.equal(2 ** (l.length - 1), s.length);
  }
}

// rules with three places: "exactly one" and "not all alike"
assert.equal(X.howMany(["one"]), 3);
assert.equal(X.howMany(["nae"]), 6);
assert.equal(X.pleased("imp").length ** 3, 27);
// the puzzle of the rules with two places for "exactly one"
{
  const l = X.pleased("one"), four = allRows(4).filter((f) => l.every((a) => l.every((b) => range(3).reduce((s, i) => s + f[2 * a[i] + b[i]], 0) === 1)));
  assert.deepEqual(four, [[0, 0, 1, 1], [0, 1, 0, 1]]);
}
assert.equal(X.howMany(["imp"]), 20);
// made from "exactly one": off, differ, not both. Made from "exactly two of four": not all alike
const one = (...r) => r.reduce((a, b) => a + b) === 1, see = (n, f) => allRows(n).filter((r) => [0, 1].some((x) => f(...r, x))).map(String);
assert.deepEqual(see(1, (a, x) => one(a, a, x)), ["0"]);
assert.deepEqual(see(2, (a, b, x) => one(a, b, x)), ["0,0", "0,1", "1,0"]);
assert.deepEqual(see(3, (a, b, c, x) => a + b + c + x === 2), allRows(3).filter(kinds.nae.like).map(String));
// "exactly two of four" is kept by none of the six
const two = allRows(4).filter((r) => r[0] + r[1] + r[2] + r[3] === 2);
for (const [, f] of X.good) assert(!keep(f, two));

// the six good rules and the rest, over all boxes with cards of the shelf and over all sets of rows of three lamps
const place = (f) => [0, 1, 2].some((i) => range(8).every((x) => f[x] === bits(3, x)[i]) || range(8).every((x) => f[x] === 1 - bits(3, x)[i]));
const names = Object.keys(kinds);
for (const s of range(2 ** names.length)) {
  const box = names.filter((_, i) => (s >> i) & 1), left = all3.filter((f, x) => box.every((k) => X.keepers(k)[x]));
  assert.equal(X.good.some(([, f]) => X.keeps(f, box)), !left.every(place));
}
for (const s of range(256)) {
  const l = allRows(3).filter((_, i) => (s >> i) & 1);
  const rules = all3.filter((f) => keep(f, l));
  assert.equal(X.good.some(([, f]) => keep(f, l)), !rules.every(place));
}
// two strong groups of three: p(x, y, p(x, y, z)) is the vote
{
  const p = (x, y, z) => (x + y + z === 1 ? x | y : x + y + z === 2 ? 1 - z : x);
  for (const [x, y, z] of allRows(3)) assert.equal(p(x, y, p(x, y, z)), +(x + y + z > 1));
}

// the election with three voters: only one voter decides, over all rules for the three questions
{
  const r = X.orders.map(X.answers);
  assert.equal(new Set(r.map(String)).size, 6);
  const fair = all3.filter((f) => f[0] === 0 && f[7] === 1), t = X.triples(r);
  const cols = t.map((v) => [0, 1, 2].map((q) => 4 * v[0][q] + 2 * v[1][q] + v[2][q]));
  let found = 0;
  for (const f of fair) for (const g of fair) for (const h of fair) {
    if (cols.some(([a, b, c]) => f[a] === g[b] && g[b] === h[c])) continue;
    found++;
    assert(f.join() === g.join() && g.join() === h.join() && place(f));
  }
  assert.equal(found, 3);
  // nobody puts Ben last
  const good = r.filter((_, i) => X.orders[i][2] !== 1);
  assert.equal(good.length, 4);
  for (const v of X.triples(good)) assert(X.orderOf(X.majority(v)) && X.orderOf(X.majority(v))[2] !== 1);
  // the piece says the truth
  for (const a of allRows(3)) assert.equal(/no order/.test(X.countryWords(a)), !X.orderOf(a));
}

// rock, paper, scissors
assert.equal(X.win(X.win(0, 1), 2), 2);
assert.equal(X.win(0, X.win(1, 2)), 0);
for (const a of range(3)) for (const b of range(3)) assert.equal(X.win(a, b), X.win(b, a));
assert.deepEqual([X.win(0, 1), X.win(1, 2), X.win(2, 0)], [1, 2, 0]);
for (let k = 0; k < 60; k++) X.wanted(any);
// three colours: whatever a vote makes of 0, 1, 2, there are three colours, each different from the one above it, of which it makes the same
for (const c of range(3)) assert(range(27).some((x) => {
  const l = [Math.floor(x / 9), Math.floor(x / 3) % 3, x % 3];
  return l.every((v, i) => v !== i) && l.filter((v) => v === c).length === 2;
}));

// vote and x + y + z together: sets of pairs with 1, 2 or 4 elements
for (const s of range(16)) {
  const l = allRows(2).filter((_, i) => (s >> i) & 1);
  if (l.length && keep(add, l)) assert([1, 2, 4].includes(l.length));
}
// the verdict on each of the boxes that can be put together from the shelf can be formed
for (const s of range(2 ** names.length)) X.verdict(names.filter((_, i) => (s >> i) & 1));
console.log("ok");
