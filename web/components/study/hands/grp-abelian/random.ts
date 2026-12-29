/* The group that belongs to a random square matrix, at one prime. */

/** The types that are tallied, as lists of exponents, with at most p³ elements. */
export const TYPES = [[], [1], [2], [1, 1], [3], [2, 1], [1, 1, 1]];
/** The largest power of p that keeps products of two entries exact. */
export const topOf = (p: number) => (p === 2 ? 20 : 12);

/** The type of (Z/p^e)^k divided by the columns: exponents, the largest first. An exponent e stands for "e or more". */
export function typeOf(matrix: number[][], p: number, e: number) {
  const q = p ** e;
  const a = matrix.map((r) => r.map((x) => x % q));
  const height = (x: number) => {
    if (x === 0) return e;
    let v = 0;
    while (x % p === 0) [x, v] = [x / p, v + 1];
    return v;
  };
  const out: number[] = [];
  const k = a.length;
  for (let s = 0; s < k; s++) {
    // An entry that p divides least often divides all others, up to a unit.
    let [v, i, j] = [e + 1, s, s];
    for (let r = s; r < k; r++)
      for (let c = s; c < k; c++) {
        const h = height(a[r][c]);
        if (h < v) [v, i, j] = [h, r, c];
      }
    out.push(v);
    if (v === e) continue;
    [a[s], a[i]] = [a[i], a[s]];
    for (const r of a) [r[s], r[j]] = [r[j], r[s]];
    const unit = inverse(a[s][s] / p ** v, q);
    for (let r = s + 1; r < k; r++) {
      const f = ((a[r][s] / p ** v) * unit) % q;
      if (f) for (let c = s; c < k; c++) a[r][c] = (((a[r][c] - ((f * a[s][c]) % q)) % q) + q) % q;
    }
  }
  return out.filter((v) => v > 0).sort((x, y) => y - x);
}
/** The inverse of a unit modulo q. */
function inverse(u: number, q: number) {
  let [a, b, x, y] = [u % q, q, 1, 0];
  while (b) {
    const t = Math.floor(a / b);
    [a, b, x, y] = [b, a - t * b, y, x - t * y];
  }
  return ((x % q) + q) % q;
}

/** The number of automorphisms of the group of this type, the exponents in decreasing order (C. J. Hillar and D. L. Rhea, 2007). */
export function automorphisms(type: number[], p: number) {
  const e = [...type].reverse();
  const n = e.length;
  return e.reduce((r, m, k) => {
    const d = e.lastIndexOf(m) + 1;
    const c = e.indexOf(m) + 1;
    return r * (p ** d - p ** k) * p ** (m * (n - d)) * p ** ((m - 1) * (n - c + 1));
  }, 1);
}
/** The probability of a type for k rows and columns, exact as long as the entries are long enough for it. */
export function chance(type: number[], p: number, k: number) {
  let r = 1 / automorphisms(type, p);
  for (let i = 1; i <= k; i++) r *= 1 - p ** -i;
  for (let i = k - type.length + 1; i <= k; i++) r *= 1 - p ** -i;
  return type.length > k ? 0 : r;
}

export const toss = (p: number, k: number) => Array.from({ length: k }, () => Array.from({ length: k }, () => Math.floor(Math.random() * p ** topOf(p))));
/** How often each of the types comes in so many throws, and last how often another one. */
export function tally(p: number, k: number, throws: number) {
  const out = Array<number>(TYPES.length + 1).fill(0);
  const names = TYPES.map(String);
  for (let i = 0; i < throws; i++) {
    const at = names.indexOf(String(typeOf(toss(p, k), p, topOf(p))));
    out[at < 0 ? TYPES.length : at]++;
  }
  return out;
}
