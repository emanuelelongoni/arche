// What the pieces calculate and check.mjs tests. The period is 2 pi, and c(n) is the mean of f(x) e^(-inx) over one round.
const { PI, sin, cos, abs, sqrt, log } = Math;

/** sin x + sin 2x / 2 + ... + sin nx / n, and the same with cosines. */
export const sines = (n, x) => { let s = 0; for (let k = 1; k <= n; k++) s += sin(k * x) / k; return s; };
export const cosines = (n, x) => { let s = 0; for (let k = 1; k <= n; k++) s += cos(k * x) / k; return s; };

// ---- an ellipse with the half axes 1 and b
export const speed = (b, t) => sqrt(sin(t) ** 2 + (b * cos(t)) ** 2);
/** The perimeter from n equal steps. */
export const around = (b, n) => { let s = 0; for (let j = 0; j < n; j++) s += speed(b, (2 * PI * j) / n); return (2 * PI * s) / n; };
export const right = (v, want) => { const a = v.toFixed(12), b = want.toFixed(12); let n = 0; while (n < a.length && a[n] === b[n]) n++; return Math.max(0, n - b.indexOf(".") - 1); };

// ---- functions drawn with straight lines: corners [x / 2 pi, height]; a pair with the same x is a jump
export const shapes = {
  hills: { name: "Three hills", p: [[0, 0.1], [0.15, 0.9], [0.3, 0.2], [0.42, 0.75], [0.5, 0.35], [0.7, 1], [0.86, -0.1], [1, 0.1]] },
  steep: { name: "A steep side", p: [[0, 0.1], [0.45, 0.1], [0.47, 0.9], [0.85, 0.7], [1, 0.1]] },
  jump: { name: "With jumps", p: [[0, 0.15], [0.35, 0.15], [0.35, 0.85], [0.7, 0.85], [0.7, 0.15], [1, 0.15]] },
};
export const height = (p, u) => { for (let i = 1; i < p.length; i++) if (u <= p[i][0] && p[i][0] > p[i - 1][0]) return p[i - 1][1] + ((u - p[i - 1][0]) / (p[i][0] - p[i - 1][0])) * (p[i][1] - p[i - 1][1]); return p.at(-1)[1]; };
/** Shares of such a function: exact integrals over the straight pieces. */
export const share = (p, n) => {
  let re = 0, im = 0;
  for (let i = 1; i < p.length; i++) {
    const [a, u] = p[i - 1], [b, v] = p[i];
    if (b === a) continue;
    if (n === 0) { re += ((u + v) / 2) * (b - a); continue; }
    const w = 2 * PI * n, m = (v - u) / (b - a); // the integral of h e^(-iwx) is i h e^(-iwx) / w + m e^(-iwx) / w^2
    for (const [x, h, s] of [[b, v, 1], [a, u, -1]]) { const c = cos(w * x), d = -sin(w * x); re += s * ((-h * d) / w + (m * c) / w ** 2), (im += s * ((h * c) / w + (m * d) / w ** 2)); }
  }
  return [re, im];
};
/** Weights for the n-th wave: the sum up to N, the average of the sums before N, the delayed average from N to 2N. */
export const weights = { sum: (N, n) => (n <= N ? 1 : 0), mean: (N, n) => Math.max(0, 1 - n / N), late: (N, n) => Math.min(1, Math.max(0, 2 - n / N)) };
export const build = (shares, weight, N, x) => { let s = shares[0][0]; for (let n = 1; n < shares.length; n++) { const w = weight(N, n); if (w === 0) break; s += 2 * w * (shares[n][0] * cos(n * x) - shares[n][1] * sin(n * x)); } return s; };

// ---- signs
/** -1 if the number of neighbouring ones among the binary digits of n is odd. */
export const sign = (n) => { let c = 0; for (let m = n; m; m >>= 1) if ((m & 3) === 3) c++; return c % 2 ? -1 : 1; };
export const size = (a, x) => { let re = 0, im = 0; a.forEach((v, n) => { re += v * cos(n * x), (im += v * sin(n * x)); }); return Math.hypot(re, im); };
export const top = (a, steps = 720) => { let m = 0; for (let j = 0; j <= steps; j++) m = Math.max(m, size(a, (PI * j) / steps)); return m; };
/** Shares of the sizes 1 and 1 + 1/sqrt(N), the larger ones at the plus signs. */
export const nearly = (N) => Array.from({ length: N }, (_, n) => (sign(n) > 0 ? 1 + 1 / sqrt(N) : -1));
export const first = (a, k, loud) => { const keep = a.map((v, n) => [v, n]); if (loud) keep.sort((p, q) => abs(q[0]) - abs(p[0]) || p[1] - q[1]); const out = a.map(() => 0); for (const [v, n] of keep.slice(0, k)) out[n] = v; return out; };

// ---- the weight of the partial sums
export const weight = (N, t) => (abs(sin(t / 2)) < 1e-12 ? 2 * N + 1 : sin((N + 0.5) * t) / sin(t / 2));
/** The mean of |weight| over a round: between its zeros by Simpson's rule. */
export const factor = (N) => { const M = 2 * N + 1, h = (2 * PI) / M; let s = 0; for (let j = 0; j <= N; j++) { const a = j * h, b = Math.min(PI, a + h), n = 24, d = (b - a) / n; for (let i = 0; i <= n; i++) s += (i === 0 || i === n ? 1 : i % 2 ? 4 : 2) * abs(weight(N, a + i * d)) * (d / 3); } return s / PI; };

// ---- sine and cosine with the shares 1 / ln n
export const slow = (n) => (n === 0 ? 3 : n === 1 ? 2 : 1 / log(n));
export const twin = (kind, N, x) => { let s = kind === "cos" ? slow(0) / 2 + slow(1) * cos(x) : 0; for (let n = 2; n <= N; n++) s += slow(n) * (kind === "cos" ? cos(n * x) : sin(n * x)); return s; };
/** The same with the weights of an average, near the limit away from 0. */
export const limit = (kind, x, N = 3000) => { let s = kind === "cos" ? slow(0) / 2 + slow(1) * cos(x) : 0; for (let n = 2; n < N; n++) s += (1 - n / N) * slow(n) * (kind === "cos" ? cos(n * x) : sin(n * x)); return s; };
