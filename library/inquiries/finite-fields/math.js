// The mathematics behind the pieces of "Arithmetic for few". No drawing here, so that check.mjs can test it.
const range = (n) => Array.from({ length: n }, (_, i) => i);
export const mod = (a, n) => ((a % n) + n) % n;
export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);

/** The world of p^n numbers c0 + c1 t + … with t^n = rule. A number is written as c0 + c1 p + c2 p² + … */
export function world(p, rule, g) {
  const n = rule.length, q = p ** n;
  const list = (x) => range(n).map((i) => Math.floor(x / p ** i) % p), join = (c) => c.reduce((s, a, i) => s + mod(a, p) * p ** i, 0);
  const add = (x, y) => (n === 1 ? (x + y) % p : join(list(x).map((a, i) => a + list(y)[i])));
  const mul = (x, y) => {
    if (n === 1) return (x * y) % p;
    const c = range(2 * n - 1).fill(0), a = list(x), b = list(y);
    a.forEach((u, i) => b.forEach((v, j) => (c[i + j] += u * v)));
    for (let k = 2 * n - 2; k >= n; k--) rule.forEach((r, i) => (c[k - n + i] += r * c[k]));
    return join(c.slice(0, n));
  };
  const powers = [1];
  for (let x = g; x !== 1 && powers.length < q; x = mul(x, g)) powers.push(x);
  return { p, n, q, g, add, mul, list, powers, place: new Map(powers.map((x, i) => [x, i])) };
}
export const name = (w, x) => {
  if (w.n === 1) return `${x}`;
  const c = w.list(x), parts = c.map((a, i) => [a, i]).filter(([a]) => a).reverse();
  return parts.map(([a, i]) => (i ? `${a > 1 ? a : ""}t${i > 1 ? "²³⁴⁵"[i - 2] : ""}` : `${a}`)).join("+") || "0";
};
export const W = {
  7: world(7, [0], 3), 13: world(13, [0], 2), 9: world(3, [1, 1], 3), 16: world(2, [1, 1, 0, 0], 2),
  8: world(2, [1, 1, 0], 2), 27: world(3, [2, 1, 0], 3), 64: world(2, [1, 1, 0, 0, 0, 0], 2), 25: world(5, [3, 1], 5),
};
/** The place of one more: 1 + g^k = g^Z(k), or undefined. */
export const onemore = (w, k) => w.place.get(w.add(1, w.powers[mod(k, w.q - 1)]));

/* The tables of four signs 0, 1, a, b = 0, 1, 2, 3. sum and product are keyed by "xy" with 1 <= x <= y. */
export const SIGNS = ["0", "1", "a", "b"];
export const sumCells = ["11", "12", "13", "22", "23", "33"], productCells = ["22", "23", "33"];
const key = (x, y) => (x < y ? `${x}${y}` : `${y}${x}`);
export const plus = (t, x, y) => (x === 0 ? y : y === 0 ? x : t.sum[key(x, y)]);
export const times = (t, x, y) => (x === 0 || y === 0 ? 0 : x === 1 ? y : y === 1 ? x : t.product[key(x, y)]);
/** The first broken rule, in words, or null. */
export function broken(t) {
  const N = SIGNS, all = [1, 2, 3], P = (x, y) => plus(t, x, y), M = (x, y) => times(t, x, y);
  for (const x of all) for (const y of range(4)) for (const z of range(y)) if (P(x, y) === P(x, z)) return { cells: [], words: `$${N[x]} + ${N[y]}$ and $${N[x]} + ${N[z]}$ are both $${N[P(x, y)]}$. So one cannot subtract $${N[x]}$.` };
  for (const x of all) for (const y of range(4)) for (const z of range(y)) if (M(x, y) === M(x, z)) return { words: `$${N[x]} \\cdot ${N[y]}$ and $${N[x]} \\cdot ${N[z]}$ are both $${N[M(x, y)]}$. So one cannot divide by $${N[x]}$.` };
  for (const x of all) for (const y of all) for (const z of all) if (P(P(x, y), z) !== P(x, P(y, z))) return { words: `$(${N[x]} + ${N[y]}) + ${N[z]} = ${N[P(P(x, y), z)]}$, but $${N[x]} + (${N[y]} + ${N[z]}) = ${N[P(x, P(y, z))]}$.` };
  for (const x of all) for (const y of all) for (const z of all) if (M(M(x, y), z) !== M(x, M(y, z))) return { words: `$(${N[x]}${N[y]})${N[z]} = ${N[M(M(x, y), z)]}$, but $${N[x]}(${N[y]}${N[z]}) = ${N[M(x, M(y, z))]}$.` };
  for (const x of all) for (const y of all) for (const z of all) if (M(x, P(y, z)) !== P(M(x, y), M(x, z))) return { words: `$${N[x]}(${N[y]} + ${N[z]}) = ${N[M(x, P(y, z))]}$, but $${N[x]}${N[y]} + ${N[x]}${N[z]} = ${N[P(M(x, y), M(x, z))]}$.` };
  return null;
}
export const clock = () => ({ sum: Object.fromEntries(sumCells.map((c) => [c, (+c[0] + +c[1]) % 4])), product: Object.fromEntries(productCells.map((c) => [c, (c[0] * c[1]) % 4])) });

/* Polynomials modulo 2 as whole numbers in base two. */
export const degree = (f) => 31 - Math.clz32(f);
export const timesTwo = (f, g) => { let r = 0; for (let i = 0; g >> i; i++) if ((g >> i) & 1) r ^= f << i; return r; };
export const divides = (g, f) => { let r = f; while (r && degree(r) >= degree(g)) r ^= g << (degree(r) - degree(g)); return r === 0; };
export const polynomials = (d) => range(1 << d).map((i) => i + (1 << d));
export const crossed = (pressed, f) => pressed.some((g) => g !== f && divides(g, f));
export const irreducible = (f) => degree(f) >= 1 && !range(1 << degree(f)).some((g) => g >= 2 && divides(g, f));
export const written = (f) => range(degree(f) + 1).reverse().filter((i) => (f >> i) & 1).map((i) => (i === 0 ? "1" : i === 1 ? "x" : `x^${i}`)).join(" + ");
/** N_d from the account: q^n is the sum of d N_d over the divisors d of n. */
export const count = (q, n) => (q ** n - range(n).filter((d) => d && n % d === 0).reduce((s, d) => s + d * count(q, d), 0)) / n;

/* Lamps on a round table. */
export const tables = [[7, 3], [13, 4], [21, 5], [31, 6]];
export const distances = (lamps, N) => { const n = Array(N).fill(0); for (const a of lamps) for (const b of lamps) if (a !== b) n[mod(b - a, N)]++; return n; };
/** The lamps that a plane through 0 gives in a world with p^3 numbers, p prime: all i with g^i in the plane of 1 and t. Only for w.n = 3. */
export const singer = (w) => { if (w.n !== 3) throw new Error("singer needs a world with p^3 numbers"); const q = w.p, N = q * q + q + 1; return [...new Set(w.powers.map((x, i) => (w.list(x)[2] === 0 ? i % N : -1)).filter((i) => i >= 0))].sort((a, b) => a - b); };

/* Signals: the height of the dot in each column. */
export const signals = [
  { name: "The ladder", h: range(12).map((i) => i + 1) },
  { name: "Disorder", h: [6, 3, 11, 5, 2, 9, 10, 1, 8, 4, 12, 7] },
  { name: "The walk", h: range(12).map((i) => W[13].powers[(i + 1) % 12]) },
];
export const common = (h, a, b) => range(h.length).filter((i) => h[i + a] !== undefined && h[i + a] === h[i] + b);
export const worst = (h) => { let m = 0; for (let a = 1 - h.length; a < h.length; a++) for (let b = 1 - h.length; b < h.length; b++) if (a || b) m = Math.max(m, common(h, a, b).length); return m; };
/** Two walkers: the row j for each column i with g^i + h^j = 1. */
export const walkers = (w, r = 1) => range(w.q - 2).map((i) => { const x = w.powers[i + 1]; for (let j = 1; j < w.q - 1; j++) if (w.add(x, w.powers[(j * r) % (w.q - 1)]) === 1) return j; });

/* Fibonacci modulo p. */
export const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
export function fibonacci(p) {
  const out = [0];
  for (let a = 0, b = 1; ; ) { [a, b] = [b, (a + b) % p]; if (a === 0 && b === 1) return out; out.push(a); }
}
export const hasroot = (p) => range(p).some((x) => (x * x) % p === 5 % p);

/** The ring of the place k under k -> pk. */
export const ring = (w, k) => { const out = [k]; for (let j = (k * w.p) % (w.q - 1); j !== k; j = (j * w.p) % (w.q - 1)) out.push(j); return out; };
export const inside = (w, d) => range(w.q - 1).filter((k) => (k * (w.p ** d - 1)) % (w.q - 1) === 0);
