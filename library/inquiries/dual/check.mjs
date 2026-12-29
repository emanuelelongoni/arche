// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from), sum = (l) => l.reduce((a, b) => a + b, 0);
const binom = (n, k) => (k < 0 || k > n ? 0 : k ? (binom(n - 1, k - 1) * n) / k : 1), fact = (n) => (n ? n * fact(n - 1) : 1);

// the board
assert.equal(X.bars.length, 36);
assert.deepEqual(X.weighing(X.goodWeights), { bad: [], all: 2 });
assert.equal(sum(range(100).map((i) => [0, 1, 0, -1][(Math.floor(i / 10) + (i % 10)) % 4])), 2);
// bars of k cells: the two remainders occur differently often, whenever k divides neither side
for (let k = 2; k < 10; k++) for (let m = 1; m < 24; m++) for (let n = 1; n < 24; n++) {
  const a = Math.min(m % k, n % k), b = Math.max(m % k, n % k), small = range(k).fill(0), whole = range(k).fill(0);
  if (!a) continue;
  range(a).forEach((r) => range(b).forEach((c) => small[(r + c) % k]++));
  range(m).forEach((r) => range(n).forEach((c) => whole[(r + c) % k]++));
  assert.equal(small[a - 1], a), assert.equal(small[k - 1], Math.max(0, a + b - k)), assert(small[a - 1] > small[k - 1]);
  assert.equal(whole[a - 1] - whole[k - 1], small[a - 1] - small[k - 1]);
}

// the figure: one solution with signs, none without
{
  let hits = [];
  const go = (n) => { if (n.length === 7) { if (X.covered(n).every((c) => c === 1)) hits.push(n); return; } for (let v = -3; v <= 3; v++) go([...n, v]); };
  go([]);
  assert.deepEqual(hits, [[1, 1, -1, 2, -1, 1, 1]]);
  const dark = X.figure.filter(([r, c]) => (r + c) % 2).length;
  assert.equal(dark, 4);
}

// soldiers
close(X.sigma + X.sigma ** 2, 1);
close(sum(range(400, 5).map((k) => X.sigma ** k * (1 + 2 / X.sigma))), 1);
for (let g = 0; g < 200; g++) {
  let a = X.army(), w = X.heavy(a);
  assert(w < 1);
  for (let i = 0; i < 40; i++) {
    const all = a.flatMap((v, k) => (v ? X.jumps(a, k).map((j) => [k, j]) : []));
    if (!all.length) break;
    const n = a.filter(Boolean).length;
    a = X.jump(a, ...all[int(all.length)]);
    assert.equal(a.filter(Boolean).length, n - 1);
    assert(X.heavy(a) <= w + 1e-9), (w = X.heavy(a));
  }
}
// three rows with eight soldiers: found by searching backwards, one soldier becomes two
{
  const key = (s) => [...s].sort((x, y) => x - y).join();
  const back = (s) => s.flatMap((p) => [1, -1, 100, -100].filter((d) => !s.includes(p + d) && !s.includes(p + 2 * d)).map((d) => [...s.filter((q) => q !== p), p + d, p + 2 * d]));
  // the row r above the line is y = r; below is y <= 0. A place is x + 100 y.
  const least = (r) => { let level = new Map([[key([100 * r]), [100 * r]]]); for (let n = 1; n < 9; n++) { for (const s of level.values()) if (s.every((p) => Math.round(p / 100) <= 0)) return n; const next = new Map(); for (const s of level.values()) for (const u of back(s)) if (u.every((p) => Math.abs(p - 100 * Math.round(p / 100)) < 5 && p > -400)) next.set(key(u), u); level = next; } return 0; };
  assert.equal(least(1), 2), assert.equal(least(2), 4), assert.equal(least(3), 8);
}

// stripes: the value does not see the stretching, and doubling doubles
for (let i = 0; i < 100; i++) { const p = [rnd() - 0.5, rnd() + 0.2], f = X.covector(p), v = [rnd(), rnd()], s = 0.5 + rnd(); close(X.value(f, p), 1), close(X.value([f[0] / s, f[1]], [v[0] * s, v[1]]), X.value(f, v)), close(X.value(f, [2 * v[0], 2 * v[1]]), 2 * X.value(f, v)); }

// the plate
{
  const r = Math.SQRT1_2;
  for (const t of [0, 0.7, 2]) X.averages(range(3).map((j) => [r * Math.cos(t + (2 * Math.PI * j) / 3), r * Math.sin(t + (2 * Math.PI * j) / 3)])).forEach((x, i) => close(x, X.disc[i]));
  // the averages over the disc, by many small rings
  let xx = 0;
  const n = 2000;
  for (let i = 0; i < n; i++) { const q = (i + 0.5) / n; xx += (q * q * 2 * q) / n; }
  close(xx, 0.5, 1e-6);
}

// seatings
{
  const all = (n) => new Set(range(n ** n).map((k) => X.seating(range(n).map((i) => Math.floor(k / n ** i) % n)))).size;
  assert.deepEqual(range(7).map(X.bell), [1, 1, 2, 5, 15, 52, 203]);
  for (let n = 1; n < 7; n++) assert.equal(all(n), X.bell(n));
  for (let n = 0; n < 9; n++) assert.equal(X.bell(n + 1), sum(range(n + 1).map((k) => binom(n, k) * X.bell(k))));
  for (let n = 0; n < 8; n++) close(sum(range(60).map((j) => (j === 0 ? +(n === 0) : j ** n / fact(j)))) / Math.E, X.bell(n), 1e-8);
}
// hats
{
  const perms = (l) => (l.length ? l.flatMap((x) => perms(l.filter((y) => y !== x)).map((p) => [x, ...p])) : [[]]);
  for (let n = 0; n < 8; n++) assert.equal(perms(range(n)).filter((p) => p.every((x, i) => x !== i)).length, sum(range(n + 1).map((k) => (-1) ** (n - k) * binom(n, k) * fact(k))));
}
// plus and minus
{
  let row = [1], out = [1];
  for (let n = 1; n < 40; n++) { row = range(n + 1).map((k) => BigInt(k) * BigInt(row[k] ?? 0) + BigInt(row[k - 1] ?? 0)); out.push(Number(row.reduce((s, x, k) => s + (k % 2 ? -x : x), 0n))); }
  assert.deepEqual(out.slice(0, 9), [1, -1, 0, 1, 1, -2, -9, -9, 50]);
  assert(out.every((x, n) => n === 2 || x !== 0));
}

// clones: the weight stays, and the prison is never empty as far as one can search
{
  close(X.cloneWeight(X.clonesStart), 2);
  for (let g = 0; g < 300; g++) { let s = X.clonesStart; for (let i = 0; i < 40; i++) { const can = s.filter((k) => X.canSplit(s, k)); if (!can.length) break; s = X.split(s, can[int(can.length)]); close(X.cloneWeight(s), 2); assert(s.some((k) => X.clonesStart.includes(k))); assert.equal(new Set(s).size, s.length); } }
}
// the hole: covered with bars of three, only for these four cells
{
  const possible = (hole) => {
    const full = range(64).map((i) => i === hole), go = () => {
      const i = full.indexOf(false);
      if (i < 0) return true;
      for (const d of [1, 8]) {
        if (d === 1 ? i % 8 > 5 : i > 47) continue;
        const b = [i, i + d, i + 2 * d];
        if (b.some((k) => full[k])) continue;
        b.forEach((k) => (full[k] = true));
        if (go()) return true;
        b.forEach((k) => (full[k] = false));
      }
      return false;
    };
    return go();
  };
  assert.deepEqual(range(64).filter((i) => (Math.floor(i / 8) + (i % 8)) % 3 === 1 && (Math.floor(i / 8) - (i % 8) + 9) % 3 === 0), [18, 21, 42, 45]);
  for (const h of [18, 21, 42, 45]) assert(possible(h));
  assert.deepEqual(range(3).map((q) => range(64).filter((i) => (Math.floor(i / 8) + (i % 8)) % 3 === q).length), [21, 22, 21]);
}
// the ring of thermometers
for (let n = 3; n < 8; n++) for (let a = 0; a < n; a++) for (let b = 0; a + b < n; b++) { const t = rnd(); let re = 0; for (let j = 0; j < n; j++) re += Math.cos((a - b) * (t + (2 * Math.PI * j) / n)) / n; close(re, a === b ? 1 : 0); }
// every whole number is 2^i a + 3^i b
for (let i = 0; i < 8; i++) assert(range(3 ** i).some((a) => (((1 - 2 ** i * a) % 3 ** i) + 3 ** i) % 3 ** i === 0));
console.log("dual: all numbers agree");
