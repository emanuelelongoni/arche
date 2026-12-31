// The mathematics behind the pieces of "No slope". No drawing here, so that check.mjs can test it.
const range = (n) => Array.from({ length: n }, (_, i) => i);
export const mod = (a, n) => ((a % n) + n) % n;
export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
export const inverse = (a, p) => range(p).find((x) => mod(a * x, p) === 1);

/* Polynomials modulo p as lists of coefficients, the constant one first. */
export const trim = (f) => { let n = f.length; while (n && !f[n - 1]) n--; return f.slice(0, n); };
export const move = (f, p) => f.map((_, i) => (i + 1 < f.length ? ((i + 1) * f[i + 1]) % p : 0));
export const slope = (f, p) => trim(f.slice(1).map((c, i) => mod((i + 1) * c, p)));
export const add = (f, g, p, u = 1, v = 1) => trim(range(Math.max(f.length, g.length)).map((i) => mod(u * (f[i] ?? 0) + v * (g[i] ?? 0), p)));
export const mul = (f, g, p) => { if (!f.length || !g.length) return []; const r = range(f.length + g.length - 1).map(() => 0); f.forEach((a, i) => g.forEach((b, j) => (r[i + j] = (r[i + j] + a * b) % p))); return trim(r); };
export const rest = (f, g, p) => { let r = trim(f); const u = inverse(g.at(-1), p); while (r.length >= g.length) { const c = r.at(-1) * u, d = r.length - g.length; r = trim(r.map((a, i) => (i >= d ? mod(a - c * g[i - d], p) : a))); } return r; };
export const common = (f, g, p) => { let [a, b] = [trim(f), trim(g)]; while (b.length) [a, b] = [b, rest(a, b, p)]; const u = inverse(a.at(-1), p); return a.map((c) => (c * u) % p); };
export const twice = (f, p) => common(f, slope(f, p), p).length > 1;
export const at = (f, x, p) => f.reduceRight((s, c) => mod(s * x + c, p), 0);
/** A polynomial for a formula. */
export const written = (f, z = "x") => trim(f).map((c, i) => [c, i]).filter(([c]) => c).reverse().map(([c, i]) => `${c > 1 || !i ? c : ""}${i ? z : ""}${i > 1 ? `^{${i}}` : ""}`).join(" + ") || "0";

/** x³ + bx + c modulo p: its multiple root (double or triple), or undefined if it has none. */
export const tip = (b, c, p) => range(p).find((r) => mod(b + 3 * r * r, p) === 0 && mod(c - 2 * r ** 3, p) === 0);

/** (x² + a)³ − (x³ + bx + c)², the coefficients from x⁴ down to 1. */
export const near = (a, b, c) => [3 * a - 2 * b, -2 * c, 3 * a * a - b * b, -2 * b * c, a ** 3 - c * c].map((x) => x + 0);

/* The curve y² = x³ + ax + b modulo p. */
export const points = (a, b, p) => range(p).flatMap((x) => range(p).filter((y) => mod(y * y - x ** 3 - a * x - b, p) === 0).map((y) => [x, y]));
export const tangent = (a, [x, y], p) => (y ? mod((3 * x * x + a) * inverse(2 * y, p), p) : undefined);
export const along = ([x, y], s, p) => range(p).map((u) => [u, mod(y + s * (u - x), p)]);

/** n = p^d m. */
export const split = (n, p) => { let d = 0; while (n % p === 0) (n /= p), d++; return { d, m: n, e: p ** d }; };

/* y' = ay with a = top/under: whole coefficients. */
export const equations = [
  { name: "\\frac1x", top: [1], under: [0, 1] },
  { name: "\\frac1{2x}", top: [1], under: [0, 2] },
  { name: "1", top: [1], under: [1] },
  { name: "x", top: [0, 1], under: [1] },
  { name: "\\frac1{x^2+1}", top: [1], under: [1, 0, 1] },
  { name: "\\frac1{x^2-2}", top: [1], under: [-2, 0, 1] },
];
export const primes = [3, 5, 7, 11, 13, 17, 19, 23];
/** The numerators of what comes out of 1 by u -> u' - au, over the powers of the denominator. */
export function chain({ top, under }, p) {
  const n = trim(top.map((c) => mod(c, p))), h = trim(under.map((c) => mod(c, p))), dh = slope(h, p), out = [[1]];
  for (let k = 0; k < p; k++) {
    const u = out.at(-1);
    out.push(add(add(mul(slope(u, p), h, p), mul([mod(k, p)], mul(u, dh, p), p), p, 1, -1), mul(n, u, p), p, 1, -1));
  }
  return out;
}
export const solvable = (e, p) => !chain(e, p).at(-1).length;

/** The binomial coefficients modulo p, rows 0 to n - 1. */
export const pascal = (n, p) => { const rows = [[1 % p]]; while (rows.length < n) { const r = rows.at(-1); rows.push([1, ...r.slice(1).map((c, i) => (c + r[i]) % p), 1]); } return rows; };
export const digits = (n, p) => (n < p ? [n] : [n % p, ...digits(Math.floor(n / p), p)]);
