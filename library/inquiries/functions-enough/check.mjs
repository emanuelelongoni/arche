// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, range = (n) => [...Array(n).keys()];

// one device: every reading strictly between the least and the greatest comes twice at least
for (let k = 0; k < 3000; k++) {
  const h = range(8).map(() => 100 * rnd()), lo = Math.min(...h), hi = Math.max(...h), level = lo + (hi - lo) * (0.001 + 0.998 * rnd()), at = X.placesAt(h, level);
  assert(at.length >= 2);
  at.forEach((t) => close(X.between(h, t), level, 1e-6));
}

assert.deepEqual(X.stretches([35, 60, 82, 82, 70, 30, 14, 20], 82), [2]);
assert.deepEqual(X.stretches([5, 60, 82, 55, 70, 30, 14, 5], 5), [7]);

// two readings one after the other give the sine
for (let k = 0; k < 500; k++) {
  const t = 7 * rnd(), a = 0.1 + 2.9 * rnd(), [u, v] = X.delayed(t, a);
  close((u * Math.cos(a) - v) / Math.sin(a), Math.sin(t), 1e-7);
}

// the photographs from the sampled, slightly offset directions: the number of crossing pairs is odd. From some exceptional
// directions towns or bridges fall together instead, and the number can be 0. In space the bridges are apart
for (const N of Object.values(X.networks)) {
  for (let a = 0; a < 360; a += 3) for (let b = -90; b <= 90; b += 5) {
    const n = X.crossings(X.photograph(N.towns, (a * Math.PI) / 180 + 1e-4, (b * Math.PI) / 180 + 1e-4), N.bridges).length;
    assert(n % 2 === 1, `${N.name} ${a} ${b}: ${n}`);
  }
  const det = (p, q, r) => p[0] * (q[1] * r[2] - q[2] * r[1]) - p[1] * (q[0] * r[2] - q[2] * r[0]) + p[2] * (q[0] * r[1] - q[1] * r[0]), T = N.towns, minus = (a, b) => a.map((v, i) => v - b[i]);
  for (const [a, b] of N.bridges) for (const [c, d] of N.bridges) if (new Set([a, b, c, d]).size === 4) assert(Math.abs(det(minus(T[b], T[a]), minus(T[c], T[a]), minus(T[d], T[a]))) > 0.02, `${a}${b}${c}${d} lie in one plane`);
}

// the kite and the other shape
assert(X.same(X.squares(X.kite), X.squares(X.second)) && !X.sameShape(X.kite, X.second));
assert.deepEqual(X.squares(X.kite), [2, 2, 4, 10, 10, 16]);
assert(X.sameShape(X.kite, X.kite.map(([x, y]) => [4 - x, 3 - y])));

// stations
assert.equal(X.lowest([[0, 10], [10, 4]], 3), 7), assert.equal(X.highest([[0, 10], [10, 4]], 3), 11);
// 11 at km 3 and 6 at km 4 are allowed one by one, but not together
assert(X.lowest([[0, 10], [10, 4]], 4) <= 6 && X.highest([[0, 10], [10, 4]], 4) >= 6 && X.highest([[0, 10], [10, 4], [3, 11]], 4) >= 10 && X.lowest([[0, 10], [10, 4], [3, 11]], 4) > 6);
assert.equal(X.lowest([[0, 10], [10, 0]], 3), 7), assert.equal(X.highest([[0, 10], [10, 0]], 3), 7);
for (let k = 0; k < 500; k++) {
  const st = range(3).map(() => [20 * rnd(), 8 * rnd()]);
  if (!X.fits(st)) continue;
  for (const F of [X.highest, X.lowest]) {
    st.forEach(([a, f]) => close(F(st, a), f));
    const x = 20 * rnd(), y = 20 * rnd();
    assert(Math.abs(F(st, x) - F(st, y)) <= Math.abs(x - y) + 1e-9);
  }
  assert(X.lowest(st, 5) <= X.highest(st, 5) + 1e-9);
}

// three of the five sheets, everywhere, also on the edges of the cells
for (let i = 0; i <= 150; i++) for (let j = 0; j <= 150; j++) assert([0, 1, 2, 3, 4].filter((q) => X.dark(i / 150, j / 150, q)).length >= 3);
for (const q of range(5)) for (const [a, b] of X.blocks(q)) for (const x of a < b ? [a, a + 1e-6, (a + b) / 2, b - 1e-6, b] : [a]) assert(!X.inStreet(x, q));
assert.deepEqual([0, 1, 2, 3, 4].map((q) => X.blocks(q).filter(([a, b]) => a === b)), [[[0, 0]], [], [], [], [[1, 1]]]);
assert.equal(X.darkSheets((245 - 195) / 250, 1 - (206 - 6) / 250), 5);

// the five functions: two refinements for illustration, tested at sampled points, and one vote with five sixths.
// They do not keep to the reserve of the proof: the second change is larger than the reserve of the first step.
{
  const phi = range(5).map(() => () => 0), steps = [3, 300];
  let size = 1;
  const patterns = steps.map((n) => {
    const cells = 5 * n, half = 2 ** 40;
    for (const q of range(5)) {
      const old = phi[q], list = [];
      let from = null;
      if (q === 0) list.push([0, 0]); // the first cell is a street, and the point 0 is a block by itself
      for (let i = 0; i <= cells; i++) {
        const street = i === cells || i % 5 === q;
        if (street && from !== null) (list.push([from / cells, i / cells]), (from = null));
        if (!street && from === null) from = i;
      }
      if ((cells - 1) % 5 === q) list.push([1, 1]);
      const vals = list.map(([a, b], i) => Math.round((old((a + b) / 2) + (size * 0.2 * (i + 1)) / list.length) * half) / half);
      phi[q] = (x) => {
        const i = list.findIndex(([, b]) => x <= b);
        if (i < 0) return vals.at(-1);
        if (x >= list[i][0] || i === 0) return vals[i];
        const s = (x - list[i - 1][1]) / (list[i][0] - list[i - 1][1]);
        return vals[i - 1] * (1 - s) + vals[i] * s;
      };
      phi[q].list = list;
    }
    size *= 1e-2;
    return phi.map((f) => f.list);
  });
  // on the first pattern the intervals of different squares are still apart after the second step
  range(5).forEach((q) => {
    const spans = [];
    for (const [a, b] of patterns[0][q]) for (const [c, d] of patterns[0][q]) {
      const v = range(9).flatMap((i) => range(9).map((j) => phi[q](a + ((b - a) * i) / 8) + Math.SQRT2 * phi[q](c + ((d - c) * j) / 8)));
      spans.push([Math.min(...v), Math.max(...v)]);
    }
    spans.sort((s, t) => s[0] - t[0]);
    spans.slice(1).forEach((s, i) => assert(s[0] > spans[i][1], "two dark squares meet"));
  });
  // the vote, on the second pattern
  const f = (x, y) => x * y, M = 1, g = range(5).map((q) => {
    const at = [];
    for (const [a, b] of patterns[1][q]) for (const [c, d] of patterns[1][q]) at.push([phi[q]((a + b) / 2) + Math.SQRT2 * phi[q]((c + d) / 2), f((a + b) / 2, (c + d) / 2) / 3]);
    at.sort((s, t) => s[0] - t[0]);
    return (v) => {
      let lo = 0, hi = at.length - 1;
      if (v <= at[0][0]) return at[0][1];
      if (v >= at[hi][0]) return at[hi][1];
      while (hi - lo > 1) at[(lo + hi) >> 1][0] <= v ? (lo = (lo + hi) >> 1) : (hi = (lo + hi) >> 1);
      if (Math.abs(v - at[lo][0]) < 1e-14) return at[lo][1];
      if (Math.abs(v - at[hi][0]) < 1e-14) return at[hi][1];
      const s = (v - at[lo][0]) / (at[hi][0] - at[lo][0]);
      return at[lo][1] * (1 - s) + at[hi][1] * s;
    };
  });
  for (let k = 0; k < 4000; k++) {
    const x = rnd(), y = rnd(), sum = range(5).reduce((s, q) => s + g[q](phi[q](x) + Math.SQRT2 * phi[q](y)), 0);
    assert(Math.abs(f(x, y) - sum) <= (5 / 6) * M);
  }
}

// a table of sums: connected networks, and at least seven cells
assert.equal(X.follow(new Set([0, 1, 4])).filter(Boolean).length, 4);
assert(X.follow(new Set([0, 1, 2, 3, 4, 8, 12])).every(Boolean));
for (let k = 0; k < 3000; k++) assert(!X.follow(new Set(range(6).map(() => Math.floor(16 * rnd())))).every(Boolean));

// the hexagon has the same shadows in three directions; the clock; the sums of three numbers
assert.deepEqual(range(180).filter((d) => X.shadowsAgree((d * Math.PI) / 180)), [30, 90, 150]);
{
  const all = range(143).filter((k) => (144 * k) % 143 === k % 143), clear = all.filter((k) => (11 * k) % 143 === 0);
  assert.equal(all.length - clear.length, 132);
}
for (const p of [1, 2]) assert.equal([0, 4, 5].reduce((s, v) => s + v ** p, 0), [1, 2, 6].reduce((s, v) => s + v ** p, 0));
