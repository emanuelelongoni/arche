// The mathematics behind the pieces. Nothing here knows about the page.
export const range = (n) => [...Array(n).keys()];
// ---- words ----
/** The lengths with which the end of v is the beginning of w. */
export const overlaps = (v, w = v) => range(v.length).map((i) => i + 1).filter((l) => v.slice(-l) === w.slice(0, l));
export const weight = (v, w = v, letters = 2) => overlaps(v, w).reduce((s, l) => s + letters ** l, 0);
/** How many words of each length 0..n do without w. */
export function without(w, n) {
  const next = (i, l) => { const s = w.slice(0, i) + l; let j = Math.min(s.length, w.length); while (s.slice(s.length - j) !== w.slice(0, j)) j--; return j; };
  let now = range(w.length).map((i) => (i ? 0 : 1)); const out = [1];
  for (let m = 0; m < n; m++) {
    const then = now.map(() => 0);
    now.forEach((v, i) => { for (const l of "HT") { const j = next(i, l); if (j < w.length) then[j] += v; } });
    out.push((now = then).reduce((a, b) => a + b));
  }
  return out;
}
export const answer = (w) => (w[1] === "H" ? "T" : "H") + w.slice(0, -1);
/** [for a, for b]: the chances that a and that b comes first are to each other like these. */
export const odds = (a, b) => [weight(b) - weight(b, a), weight(a) - weight(a, b)];
export function toss(a, b, chance = Math.random) { let s = ""; for (;;) { s += chance() < 0.5 ? "H" : "T"; if (s.endsWith(a)) return [s, 0]; if (s.endsWith(b)) return [s, 1]; } }
// ---- dominoes ---- a pile as a list of [place, height]
export const fall = (pile, p) => [...pile, [p, 1 + Math.max(0, ...pile.filter(([q]) => Math.abs(p - q) < 2).map(([, h]) => h))]];
export const look = (pile) => pile.map((d) => d.join()).sort().join(" ");
/** In how many orders the dominoes of this pile can have fallen. */
export function orders(pile) {
  if (!pile.length) return 1;
  const top = pile.filter(([p, h]) => !pile.some(([q, g]) => g > h && Math.abs(p - q) < 2));
  return top.reduce((s, d) => s + orders(pile.filter((e) => e !== d)), 0);
}
export const quotient = (q, n) => { const a = []; for (let i = 0; i < n; i++) a.push((i ? 0 : 1) - q.slice(1).reduce((s, c, j) => s + (i > j ? c * a[i - j - 1] : 0), 0)); return a; };
// ---- up and down ----
export const triangle = (n) => { const t = [[1]]; while (t.length < n) { const up = [...t.at(-1)].reverse(), row = [0]; up.forEach((v) => row.push(row.at(-1) + v)); t.push(row); } return t; };
export const races = (n) => { const r = [1]; for (let m = 1; m <= n; m++) { let s = 0, b = 1; for (let k = 1; k <= m; k++) { b = (b * (m - k + 1)) / k; s += b * r[m - k]; } r.push(s); } return r; };
const factorial = (n) => range(n).reduce((a, i) => a * (i + 1), 1), root = Math.sqrt(5);
export const growing = {
  updown: ["Up and down", triangle(14).map((r) => r.at(-1)), (n) => (4 / Math.PI) * (2 / Math.PI) ** n * factorial(n), "\\tfrac{\\pi}{2}"],
  races: ["Races with ties", races(13), (n) => factorial(n) / (2 * Math.log(2) ** (n + 1)), "\\ln 2"],
  words: ["Words without HH", without("HH", 13), (n) => ((5 + 3 * root) / 10) * ((1 + root) / 2) ** n, "\\tfrac{\\sqrt5 - 1}{2}"],
};
// ---- odd or even ---- the first n coefficients, as 0 and 1
const solve = (n, f) => { const a = []; for (let i = 0; i < n; i++) a.push(f(a, i) & 1); return a; };
export const parity = {
  brackets: ["Brackets", (n) => solve(n, (a, i) => (i ? range(i).reduce((s, j) => s + a[j] * a[i - 1 - j], 0) : 1))],
  fibonacci: ["Fibonacci", (n) => solve(n, (a, i) => (i < 2 ? 1 : a[i - 1] + a[i - 2]))],
  choose: ["Ways to choose", (n) => { const a = []; for (let m = 0; a.length < n; m++) for (let k = 0; k <= m; k++) a.push((k & (m - k)) === 0 ? 1 : 0); return a.slice(0, n); }],
  sums: ["Sums for n", (n) => { const a = solve(n, (_, i) => +(i === 0)); for (let m = 1; m < n; m++) for (let i = m; i < n; i++) a[i] ^= a[i - m]; return a; }],
};
// ---- the shortest rule ----
const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0n ? -a : a);
const q = (a, b = 1n) => { if (b < 0n) (a = -a), (b = -b); const g = gcd(a, b) || 1n; return [a / g, b / g]; };
const add = (x, y) => q(x[0] * y[1] + y[0] * x[1], x[1] * y[1]), mul = (x, y) => q(x[0] * y[0], x[1] * y[1]), minus = (x) => [-x[0], x[1]];
/** Berlekamp and Massey: the smallest r and c with s_n = c_1 s_(n-1) + ... + c_r s_(n-r) for all n >= r that are given. */
export function shortest(list) {
  const s = list.map((v) => q(BigInt(v))), zero = q(0n);
  let C = [q(1n)], B = [q(1n)], L = 0, m = 1, b = q(1n);
  for (let n = 0; n < s.length; n++) {
    let d = s[n];
    for (let i = 1; i <= L; i++) d = add(d, mul(C[i] ?? zero, s[n - i]));
    if (d[0] === 0n) { m++; continue; }
    const T = C, f = minus(mul(d, q(b[1], b[0])));
    C = range(Math.max(C.length, B.length + m)).map((i) => add(C[i] ?? zero, i >= m ? mul(f, B[i - m] ?? zero) : zero));
    if (2 * L <= n) (L = n + 1 - L), (B = T), (b = d), (m = 1); else m++;
  }
  return { r: L, c: range(L).map((i) => minus(C[i + 1] ?? zero)) };
}
export const next = (list, { c }) => c.reduce((s, x, i) => add(s, mul(x, q(BigInt(list[list.length - 1 - i])))), q(0n));
const choose = (n, k) => range(k).reduce((a, i) => (a * (n - i)) / (i + 1), 1);
export const guesses = {
  tails: ["Words without HHHHH", without("HHHHH", 15)],
  disc: ["Parts of a disc", range(16).map((i) => choose(i + 1, 4) + choose(i + 1, 2) + 1)],
  updown: ["Up and down", triangle(16).map((r) => r.at(-1))],
};
