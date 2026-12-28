// The three solutions of t³ = at² + bt + c in the complex numbers, and the sums of their powers.

/** s₀, s₁, …, s_n: the traces of the powers of the matrix with the rows (0, 0, c), (1, 0, b), (0, 1, a). */
export function sums(a: number, b: number, c: number, n: number) {
  const s = [3, a, a * a + 2 * b];
  for (let k = 3; k <= n; k++) s.push(a * s[k - 1] + b * s[k - 2] + c * s[k - 3]);
  return s.slice(0, n + 1);
}
/** How many different solutions there are. */
export function different(a: number, b: number, c: number) {
  const [p, q, r] = [-a, -b, -c];
  if (18 * p * q * r - 4 * p ** 3 * r + p * p * q * q - 4 * q ** 3 - 27 * r * r) return 3;
  return p * p === 3 * q ? 1 : 2;
}
/** One real solution x, and the other two as m ± √d. */
export function solutions(a: number, b: number, c: number) {
  const f = (t: number) => ((t - a) * t - b) * t - c;
  const far = 1 + Math.abs(a) + Math.abs(b) + Math.abs(c);
  // A whole solution is found exactly. If two solutions are equal, all three are whole.
  let x = Array.from({ length: 2 * far + 1 }, (_, i) => i - far).find((t) => f(t) === 0);
  if (x === undefined) {
    let [lo, hi] = [-far, far];
    for (let i = 0; i < 80; i++) {
      const mid = (lo + hi) / 2;
      if (f(mid) < 0) lo = mid;
      else hi = mid;
    }
    x = (lo + hi) / 2;
  }
  const m = (a - x) / 2;
  return { x, m, d: m * m + b + x * (a - x) };
}
/** The sum of the k-th powers of m + √d and m − √d. */
export function pair(m: number, d: number, k: number) {
  let [u, v] = [2, 2 * m];
  for (let i = 0; i < k; i++) [u, v] = [v, 2 * m * v - (m * m - d) * u];
  return u;
}
