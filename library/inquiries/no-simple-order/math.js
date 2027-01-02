// What the pieces show, without any drawing.
export const factor = (n) => {
  const out = [];
  for (let p = 2; p * p <= n; p++) {
    let a = 0;
    while (n % p === 0) (n /= p), a++;
    if (a) out.push([p, a]);
  }
  if (n > 1) out.push([n, 1]);
  return out;
};
// the numbers of subgroups with p^a elements that Sylow allows
export const allowed = (n, p, a) => {
  const m = n / p ** a, out = [];
  for (let d = 1; d <= m; d++) if (m % d === 0 && d % p === 1) out.push(d);
  return out;
};
export const alone = (n, p) => factor(n).some(([q, a]) => q === p && allowed(n, p, a).length === 1);
export const passes = (n) => n > 1 && factor(n).every(([p, a]) => allowed(n, p, a).length > 1);

// the reasons of chapters two to four, for a number that has passed the first test
const half = (k) => { let f = 1; for (let i = 3; i <= k; i++) f *= i; return f; }; // k!/2 for k > 1
const home = (n, k) => k > 15 || half(k) % n === 0;
export const reasons = {
  half: (n) => n % 4 === 2,
  room: (n) => {
    const all = factor(n), need = (p) => allowed(n, p, 1)[1] * (p - 1);
    const sum = (skip) => all.reduce((s, [p, a]) => s + (a === 1 && p !== skip ? need(p) : 0), 0);
    return n - sum(0) < 1 || all.some(([q, b]) => n - sum(q) <= q ** b);
  },
  few: (n) => factor(n).some(([p, a]) => allowed(n, p, a).slice(1).every((k) => !home(n, k))),
  six: (n) => n !== 60 && n !== 360 && factor(n).some(([p, a]) => allowed(n, p, a).slice(1).every((k) => k <= 6)),
  two: (n) => factor(n).length === 2 && factor(n).some(([, a]) => a === 1),
};

// how many numbers up to N pass the first test, for all N up to a million at the marks
export const survivors = (top, marks) => {
  const least = new Uint32Array(top + 1), out = [];
  for (let p = 2; p <= top; p++) if (!least[p]) for (let m = p; m <= top; m += p) if (!least[m]) least[m] = p;
  let count = 0, at = 0;
  for (let n = 1; n <= top; n++) {
    let ok = n > 1, rest = n;
    const ds = [1], parts = [];
    while (rest > 1) {
      const p = least[rest];
      let q = 1;
      while (rest % p === 0) (rest /= p), (q *= p);
      parts.push([p, q]);
    }
    if (parts.length < 2) ok = false;
    else if (ok) {
      const [big, full] = parts.at(-1);
      if (big > n / full) ok = false;
      for (let i = parts.length - 1; ok && i >= 0; i--) {
        const [p, q] = parts[i], m = n / q;
        ok = false;
        if (ds.length === 1) for (const [r, s] of parts) { const len = ds.length; for (let e = r; e <= s; e *= r) for (let j = 0; j < len; j++) ds.push(ds[j] * e); }
        for (const d of ds) if (d > 1 && d % p === 1 && m % d === 0) { ok = true; break; }
      }
    }
    if (ok) count++;
    if (n === marks[at]) out.push(count), at++;
  }
  return out;
};

// the orders of the elements in the two groups with 20160 elements
export const ordersL = { 1: 1, 2: 315, 3: 2240, 4: 3780, 5: 8064, 7: 5760 };
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const ordersA = (() => {
  const out = {};
  const go = (left, most, parts) => {
    if (!left) {
      if (parts.reduce((s, c) => s + c - 1, 0) % 2) return;
      let size = 40320, same = 0, last = 0;
      for (const c of parts) (same = c === last ? same + 1 : 1), (last = c), (size /= c * same);
      const o = parts.reduce((a, b) => (a * b) / gcd(a, b), 1);
      out[o] = (out[o] ?? 0) + size;
    }
    for (let c = Math.min(left, most); c; c--) go(left - c, c, [...parts, c]);
  };
  go(8, 8, []);
  return out;
})();
export const draw = (orders, r) => {
  let k = Math.floor(r * 20160);
  for (const [o, n] of Object.entries(orders)) if ((k -= n) < 0) return Number(o);
};

// rearrangements of five things, as lists
export const ones = [], twos = [];
const swap = (...pairs) => { const g = [0, 1, 2, 3, 4]; for (const [a, b] of pairs) (g[a] = b), (g[b] = a); return g; };
for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) {
  ones.push(swap([a, b]));
  for (let c = a + 1; c < 5; c++) for (let d = c + 1; d < 5; d++) if (c !== b && d !== b) twos.push(swap([a, b], [c, d]));
}
export const after = (g, h) => h.map((x) => g[x]); // first h, then g
export const middle = (u, v) => {
  const w = after(u, v), one = (g) => g.every((x, i) => x === i);
  let p = w, before = null;
  const all = [w];
  while (!one(p)) (p = after(w, p)), all.push(p);
  before = all[all.length / 2 - 1];
  return { order: all.length, z: before };
};
export const moved = (g) => g.filter((x, i) => x !== i).length;
export const divisors = (n) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
