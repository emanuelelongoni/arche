// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, ok = assert;
const prod = (l) => l.reduce((a, b) => a * b, 1);

// worlds with a step
same(X.splits(693, 4), [[9, 77], [21, 33]]);
same(X.several(4, 2), [441, 693]);
same(X.splits(441, 4), [[9, 49], [21, 21]]);
same(X.splits(1296, 5), [[6, 6, 6, 6], [16, 81]]);
ok(X.splits(105 * 105, 8).some((r) => String(r) === "9,25,49") && X.whole(105, 8));
same([21 * 209, 33 * 133, 57 * 77], [4389, 4389, 4389]), ok(X.splits(4389, 4).length === 3);
ok(X.splits(3 * 7 * 11 * 19 * 23 * 31, 4).length === 15 && 9 * 7 * 5 * 3 === 945);
for (let n = 5; n < 2000; n += 4) { // which cannot be split
  const p = X.primes(n);
  ok(X.whole(n, 4) === ((p.length === 1) || (p.length === 2 && p.every((q) => q % 4 === 3))));
}
for (const m of [4, 5, 8]) for (const n of X.several(m, 7)) {
  const s = X.splits(n, m);
  ok(s.length > 1 && s.length <= 4 && s.every((r) => prod(r) === n && r.every((d) => d % m === 1 && X.whole(d, m))));
}
for (let m = 1; m <= 12; m++) { // fixed lengths exactly for at most two kinds
  const h = m === 1 ? 1 : X.kinds(m).length;
  ok((h <= 2) === [1, 2, 3, 4, 6].includes(m));
  if (h <= 2) for (let n = 1 + m; n < 3000; n += m) ok(new Set(X.splits(n, m).map((r) => r.length)).size === 1);
  if (m > 2) {
    const u = X.uneven(m);
    ok((u === null) === (h <= 2));
    if (u) ok(BigInt(prod(u[0])) === u[0].reduce((a, b) => a * BigInt(b), 1n) && prod(u[0]) === prod(u[1]) && u[0].length !== u[1].length && u.flat().every((d) => d % m === 1 && X.whole(d, m)), `step ${m}`);
    for (const r of X.kinds(m)) ok(Number.isSafeInteger(X.first(r, m) ** X.order(r, m)) && X.first(r, m) ** X.order(r, m) % m === 1);
  }
}

// rulers
const all = (n) => { // by a search over all pairs of sets
  const out = [];
  const go = (A, B, k) => {
    const c = X.sums(A, B, n);
    if (c.some((v, i) => v > (i < n ? 1 : 0))) return;
    while (k < n && c[k]) k++;
    if (k === n) return out.push([A, B]);
    go([...A, k], B, k + 1), go(A, [...B, k], k + 1);
  };
  go([0], [0], 1);
  return out.filter(([A]) => A.includes(1));
};
const ordered = (n) => (n === 1 ? 1 : Array.from({ length: n - 1 }, (_, i) => i + 2).filter((d) => n % d === 0).reduce((s, d) => s + ordered(n / d), 0));
for (let n = 2; n <= 36; n++) ok(all(n).length === ordered(n) && all(n).every(([A, B]) => X.good(A, B, n)), `${n}`);
same([6, 12, 2, 4, 8, 16, 32].map(ordered), [3, 8, 1, 2, 4, 8, 16]);
ok(X.good([0, 1, 6, 7], [0, 2, 4], 12) && X.good([0, 12], Array.from({ length: 12 }, (_, i) => i), 24));
const times = (a, b) => a.reduce((s, u, i) => (b.forEach((v, j) => (s[i + j] = (s[i + j] ?? 0) + u * v)), s), []);
same(times([1, 1], [1, 0, 1, 0, 1]), [1, 1, 1, 1, 1, 1]), same(times([1, 1, 1], [1, 0, 0, 1]), [1, 1, 1, 1, 1, 1]);
same(times([1, 1], [1, -1, 1]), [1, 0, 0, 1]), same(times([1, 1, 1], [1, -1, 1]), [1, 0, 1, 0, 1]);

// shapes
for (const l of X.LATTICES) { // closed under multiplication by s, and the shortest numbers are a basis
  const [v, w] = X.short(l.basis), n = Math.abs(X.cell(l.basis)), inside = (p) => X.cell([p, l.basis[1]]) % n === 0 && X.cell([l.basis[0], p]) % n === 0;
  for (const [a, b] of l.basis) ok(inside([-5 * b, a]), l.name);
  ok(Math.abs(X.cell([v, w])) === n && [5, 1.5].includes(X.size(w) / X.size(v)));
  ok(X.right(l.basis) === (v[0] * w[0] + 5 * v[1] * w[1] === 0 && X.size(w) === 5 * X.size(v)));
}
same(X.LATTICES.map((l) => X.right(l.basis)), [true, true, true, false, false, false]);
const sum = (n, d) => { for (let b = 0; d * b * b <= n; b++) if (Number.isInteger(Math.sqrt(n - d * b * b))) return true; return false; };
same([3, 7, 23, 29, 41].map((p) => sum(p, 5)), [false, false, false, true, true]);
same([6, 14, 46].map((p) => sum(p, 5)), [true, true, true]);
for (let p = 7; p < 3000; p++) if (X.prime(p)) ok(sum(p, 5) === ([1, 9].includes(p % 10) && p % 4 === 1) && sum(2 * p, 5) === ([3, 7].includes(p % 10) && p % 4 === 3));
ok(![2, 3].some((n) => sum(n, 5)) && ![2, 5].some((n) => sum(n, 6)) && !sum(2, 3) && !sum(3, 26));

// between a square and a cube
same(X.search(2), [[5, 3]]), same(X.argument(2), [[5, 3]]);
same(X.argument(26), [[207, 35]]), same(X.search(26), [[1, 3], [207, 35]]);
same(X.argument(19), []), same(X.search(19), [[18, 7]]);
same(X.argument(7), []), same(X.search(7), [[1, 2], [181, 32]]);
for (let k = 1; k <= 50; k++) for (const p of X.argument(k)) ok(X.search(k).some((r) => String(r) === String(p)), `${k}`);
const cube = (a, b, d) => [a ** 3 - 3 * d * a * b * b, 3 * a * a * b - d * b ** 3]; // (a + b sqrt(-d))^3
same(cube(3, 1, 19), [-144, 8]), same(cube(1, 1, 7), [-20, -4]);

// primes in a row
for (let q = 2; q <= 400; q++) {
  const good = (top) => Array.from({ length: top + 1 }, (_, n) => X.euler(n, q)).every(X.prime);
  ok(good(q - 2) === [2, 3, 5, 11, 17, 41].includes(q));
  let k = 0; while (3 * (k + 2) ** 2 <= 4 * q - 1) k++;
  ok(good(k) === good(q - 2)), ok((k + 1 > 3) === (q >= 13));
}
same(Array.from({ length: 7 }, (_, n) => X.euler(n, 41)), [41, 43, 47, 53, 61, 71, 83]);

// sentences
ok(X.worldSay(693, 4) === "$693$ can be split in $2$ ways, always into $2$ factors." && X.worldSay(1296, 5) === "$1296$ can be split in $2$ ways, into $2$ or $4$ factors.");
ok(X.rulerSay([0, 1], [0, 2, 4], 6) === "Each field is reached once.");
for (let q = 2; q <= 50; q++) ok(X.rowSay(q).includes("all") || X.rowSay(q).includes("not a prime") || q === 2);

// messages
const letters = Object.entries(X.MORSE), read = (s) => (s === "" ? [""] : letters.filter(([, w]) => s.startsWith(w)).flatMap(([a, w]) => read(s.slice(w.length)).map((r) => a + r)));
const sos = read("000111000");
ok(letters.length === 26 && new Set(Object.values(X.MORSE)).size === 26 && ["SOS", "VTB", "IJS"].every((r) => sos.includes(r)));
const every = (n) => Array.from({ length: 2 ** n }, (_, i) => i.toString(2).padStart(n, "0"));
const most = X.CODES.map((c) => Math.max(...Array.from({ length: 8 }, (_, n) => every(n + 1)).flat().map((s) => X.readings(s, c).length)));
ok(most[0] > 1 && most[1] === 1 && most[2] === 1 && most[3] > 1 && most.every((k) => k <= 12), String(most));
ok([1, 2].every((n) => every(n).every((s) => X.readings(s, X.CODES[0]).length <= 1)));
same(X.readings("010", X.CODES[0]), [["0", "10"], ["01", "0"]]);
same(X.readings("0111", X.CODES[1]), [["01", "11"]]), same(X.readings("01111", X.CODES[1]), [["0", "11", "11"]]);
{ // the law, for all lists of at most three words with at most three signs, on messages with at most seven signs
  const words = [1, 2, 3].flatMap(every), lists = [];
  for (let i = 0; i < 14; i++) for (let j = i; j < 14; j++) for (let k = j; k < 14; k++) lists.push([...new Set([words[i], words[j], words[k]])]);
  for (const l0 of lists) {
    const l = l0.filter((w) => X.readings(w, l0.filter((v) => v !== w)).length === 0), is = (s) => X.readings(s, l).length > 0;
    let unique = true, whole = true;
    for (let n = 1; n <= 7; n++) for (const s of every(n)) {
      if (X.readings(s, l).length > 1) unique = false;
      for (let i = 0; i <= n; i++) if (is(s.slice(0, i)) && is(s.slice(i))) for (let j = i; j <= n; j++) if (is(s.slice(0, j)) && is(s.slice(j)) && !is(s.slice(i, j))) whole = false;
    }
    ok(unique === whole, l.join());
  }
}
// lengths: at most h primes in an irreducible number, ratio at most h / 2
for (const m of [5, 7, 8]) { const h = X.kinds(m).length; for (let n = 1 + m; n < 4000; n += m) { if (X.whole(n, m)) ok(X.primes(n).length <= h); const l = X.splits(n, m).map((r) => r.length); ok(Math.max(...l) <= (h / 2) * Math.min(...l)); } }
