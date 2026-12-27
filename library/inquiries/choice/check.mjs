// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import fs from "node:fs";
import * as X from "./math.js";
const text = fs.readFileSync(new URL("./text.md", import.meta.url), "utf8");
const says = (s) => assert(text.includes(s), `the text no longer says: ${s}`);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const pairs = (n) => range(n).flatMap((i) => range(i).map((j) => [j, i]));
const every = function* (n) {
  const P = pairs(n);
  for (let v = 0; v < 2 ** P.length; v++) yield X.vote(n, (i, j) => !!((v >> P.findIndex(([a, b]) => a === i && b === j)) & 1));
};

// four things: the rule names one, and every exchange that keeps the decisions keeps it
for (const T of every(4)) {
  assert([1, 2, 3].includes(X.top(T).length));
  const x = X.four(T);
  for (const p of X.symmetries(T)) assert.equal(p[x], x);
}
// other numbers: some decisions under which nobody stays in place; and the votes of all numbers are decisions
for (const n of [3, 5, 6, 7, 8, 9]) {
  const T = X.table(n);
  for (const [i, j] of pairs(n)) assert.notEqual(T[i][j], T[j][i]);
  assert.deepEqual(X.still(T), [], `${n}`);
}
// six and eight, with triples that follow the names (any decision is allowed there): fairness on votes with symmetries that also keep the triples
{
  const sorted = (s) => [...s].sort((a, b) => a - b).join();
  let seed = 5;
  const any = (n) => (seed = (seed * 48271) % 2147483647) % n;
  for (const n of [6, 8]) {
    assert((n * (n - 1)) / 2 % n);
    for (let run = 0; run < 400; run++) {
      const T = run ? X.vote(n, () => any(2) === 1) : X.table(n), all = X.symmetries(T), three = {};
      for (const a of range(n)) for (const b of range(a)) for (const c of range(b)) three[sorted([a, b, c])] = [a, b, c][any(3)];
      const good = all.filter((p) => Object.entries(three).every(([s, w]) => three[sorted(s.split(",").map((i) => p[i]))] === p[w]));
      const x = X.byGroups(T, (a, b, c) => three[sorted([a, b, c])]);
      assert(range(n).includes(x));
      for (const p of good) assert.equal(p[x], x);
    }
  }
  // five: decisions for pairs and triples that a step by one seat respects
  const T = X.table(5), step = (i) => (i + 1) % 5, three = {};
  for (const a of range(5)) for (const b of range(a)) for (const c of range(b)) {
    let s = [a, b, c], w = a;
    if (sorted(s) in three) continue;
    let k = 0;
    do (three[sorted(s)] = w), (s = s.map(step)), (w = step(w)), k++;
    while (!(sorted(s) in three));
    assert.equal(k, 5);
  }
  assert.equal(Object.keys(three).length, 10);
  for (const [s, w] of Object.entries(three)) assert.equal(three[sorted(s.split(",").map((i) => step(+i)))], step(w));
  for (const [i, j] of pairs(5)) assert.equal(T[i][j], T[step(i)][step(j)]);
}

// the lamp with n switches: two ways
for (const n of [1, 2, 3, 4]) {
  let ways = 0;
  for (let v = 0; v < 2 ** 2 ** n; v++) if (!X.wrong(range(2 ** n).map((p) => (v >> p) & 1), n).length) ways++;
  assert.equal(ways, 2);
}
// two boards: against every plan of the piece the rows differ at one switch, for First's plans and for Second's
for (const plan of Object.values(X.plans))
  for (const first of [true, false]) {
    const R = [[], []];
    if (first) for (const r of R) r.push(...plan(r));
    let k = 0;
    for (let i = 0; i < 40; i++) {
      const me = R[k], other = R[1 - k];
      if (i === 0) me.push(1);
      else if (i === 1) me.push(1 - other[me.length], ...other.slice(me.length + 1));
      else {
        const more = other.slice(me.length);
        assert(more.length);
        me.push(...more);
      }
      me.push(...plan(me));
      k = 1 - k;
      if (i) assert.equal(X.differ(...R).length, 1);
    }
  }

// names: all 3^8, at most four questions, and the two parts are as the text says
for (let v = 0; v < 3 ** 8; v++) {
  const c = X.climb((p) => (Math.floor(v / 3 ** p) % 3) + 1);
  assert(c.parts.length <= 4 && (c.small & c.large) === c.small && c.small !== c.large);
  const bit = 1 << (c.x - 1);
  assert(c.large & bit && !(c.small & bit));
}

// the forecaster
{
  const m = 12, all = X.histories(m);
  assert.equal(all.length, 4096);
  says("$4096$");
  assert.equal(new Set(all.map(String)).size, 4096);
  for (let run = 0; run < 4096; run += 7) {
    const h = all[run];
    let last = -1, wrong = false;
    for (let t = 0; t <= m; t++) {
      const k = X.believe(all, h.slice(0, t));
      assert(wrong ? k > last : k >= last);
      wrong = t < m && all[k][t] !== h[t];
      last = k;
    }
  }
  const past = [];
  for (let t = 0; t < m; t++) past.push(1 - all[X.believe(all, past)][t]);
  for (let t = 0; t < m; t++) assert.notEqual(all[X.believe(all, past.slice(0, t))][t], past[t]);
}

// the railway: every tree chooses one station for each town, and there are trees
{
  const sizes = [2, 3, 2], all = X.railway(sizes), P = X.places(all);
  assert.equal(all.length, 14);
  assert.equal(P.length, 11);
  let trees = 0;
  for (let v = 0; v < 2 ** 14; v++) {
    const open = all.filter((_, i) => (v >> i) & 1);
    if (open.length !== 10 || X.reach("c", open).size !== 11) continue;
    trees++;
    assert.equal(X.onTrips(open).length, 0);
    for (const c of X.chosen(open, 3)) assert.equal(c.length, 1);
  }
  assert(trees > 0);
  // the rule for a net on a list, on many nets
  let seed = 11;
  const any = (n) => (seed = (seed * 48271) % 2147483647) % n;
  for (let run = 0; run < 300; run++) {
    const n = 3 + any(9), name = range(n).map((i) => i + 1).sort(() => any(3) - 1), lines = [];
    for (let i = 1; i < n; i++) lines.push([name[i], name[any(i)]]);
    for (let i = 0; i < n; i++) {
      const a = 1 + any(n), b = 1 + any(n);
      if (a !== b && !lines.some((l) => l.includes(a) && l.includes(b))) lines.push([a, b]);
    }
    const keep = X.homeward(n, lines);
    assert(keep.every(([a, b]) => lines.some((l) => l.includes(a) && l.includes(b))));
    assert.equal(X.reach(1, keep).size, n);
    assert.equal(X.onTrips(keep).length, 0);
  }
}

// arrows: all rows of 12, from both sides
for (let v = 0; v < 2 ** 12; v++) {
  const row = range(12).map((i) => ((v >> i) & 1 ? 1 : -1)), isA = (i) => i % 2 === 0, r = X.decide(row, isA);
  for (const [a, b] of r.pairs) assert((b - a) % 2 === 1 && row[a] > 0 && row[b] < 0);
  for (let k = 1; k < r.rest.length; k++) assert((r.rest[k] - r.rest[k - 1]) % 2 === 1 && !(row[r.rest[k - 1]] > 0 && row[r.rest[k]] < 0));
  if (r.gap) assert.notEqual(isA(r.gap[0]), isA(r.gap[1]));
  const back = row.map((a) => -a).reverse(), q = X.decide(back, (i) => isA(11 - i));
  assert.equal(q.how, r.how);
  assert.equal(q.way + r.way, 0);
  assert.deepEqual(q.pairs.map(([a, b]) => [11 - b, 11 - a]).sort().join(), r.pairs.map((p) => [...p]).sort().join());
}
// rings: take out neighbours who point at each other; what remains points the same way
for (const n of [2, 4, 6, 8, 10])
  for (let v = 0; v < 2 ** n; v++) {
    let ring = range(n).map((i) => [i, (v >> i) & 1 ? 1 : -1]);
    for (let more = true; more && ring.length; ) {
      more = false;
      for (let k = 0; k < ring.length; k++) {
        const a = ring[k], b = ring[(k + 1) % ring.length];
        if (a[1] > 0 && b[1] < 0) {
          assert((a[0] + b[0]) % 2);
          ring = ring.filter((x) => x !== a && x !== b);
          more = true;
          break;
        }
      }
    }
    assert(ring.length % 2 === 0 && new Set(ring.map((x) => x[1])).size <= 1);
  }
// two colours of a small net without odd round trips: two ways
assert.equal(X.wrong([0, 1, 1, 0], 2).length, 0);
