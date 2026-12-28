// The numbers behind the pieces of "The same move".

/** The cat map on a picture with N times N points. */
export const step = ([x, y], N) => [(2 * x + y) % N, (x + y) % N];
/** The table of k steps modulo N, as [a, b, c, d]. */
export const power = (k, N) => { let m = [1 % N, 0, 0, 1 % N]; for (let i = 0; i < k; i++) { const [a, b, c, d] = m; m = [(2 * a + c) % N, (2 * b + d) % N, (a + c) % N, (b + d) % N]; } return m; };
export const same = (m, N) => m[0] === 1 % N && m[1] === 0 && m[2] === 0 && m[3] === 1 % N;
export const period = (N) => { let k = 1; while (!same(power(k, N), N)) k++; return k; };
/** The colour of the picture at a place between 0 and 1: 0 paper, 1 cat, 2 eyes, 3 nose. */
export const cat = (u, v) => {
  const x = Math.abs(u - 0.5), near = (a, b, r) => Math.hypot(u - a, v - b) < r;
  if (near(0.36, 0.5, 0.065) || near(0.64, 0.5, 0.065)) return 2;
  if (near(0.5, 0.65, 0.05)) return 3;
  if (Math.hypot(x / 0.36, (v - 0.57) / 0.31) < 1) return 1;
  return v > 0.1 && v < 0.45 && x > 0.1 && x < 0.35 && v > 0.1 + 1.1 * Math.abs(x - 0.25) ? 1 : 0;
};
/** The picture after k steps, as a list of rows. A point p goes to A^k p. */
export const picture = (k, N) => {
  const [a, b, c, d] = power(k, N), out = Array.from({ length: N }, () => Array(N).fill(0));
  for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) out[(c * x + d * y) % N][(a * x + b * y) % N] = cat((x + 0.5) / N, (y + 0.5) / N);
  return out;
};

/** Two moves of seven points: f(i) is the place where i goes. */
export const left = [2, 0, 4, 5, 1, 6, 3], right = [5, 6, 0, 1, 3, 2, 4];
/** The move g after the names a and b have been exchanged. */
export const rename = (g, a, b) => { const r = (i) => (i === a ? b : i === b ? a : i); return g.map((_, i) => r(g[r(i)])); };
export const agree = (f, g) => f.filter((x, i) => g[i] === x).length;
export const cycles = (f) => { const seen = new Set(), out = []; f.forEach((_, i) => { let n = 0; for (let j = i; !seen.has(j); j = f[j]) seen.add(j), n++; if (n) out.push(n); }); return out.sort((a, b) => b - a); };

/** The places that a point visits modulo p, and whether they all lie on its line through zero. */
export const orbit = (v, p) => { const out = [v]; for (let w = step(v, p); w[0] !== v[0] || w[1] !== v[1]; w = step(w, p)) out.push(w); return out; };
export const stays = (v, p) => { const w = step(v, p); return (v[0] * w[1] - v[1] * w[0]) % p === 0; };

/** The ranks of the powers for chains of these lengths. */
export const ranks = (rows) => { const out = []; for (let k = 0; !out.length || out.at(-1) > 0; k++) out.push(rows.reduce((a, m) => a + Math.max(0, m - k), 0)); return out; };
export const wanted = [9, 5, 2, 1, 0];
/** The chains of the square. */
export const halves = (rows) => rows.flatMap((m) => [Math.ceil(m / 2), Math.floor(m / 2)]).filter(Boolean).sort((a, b) => b - a);
export const target = [4, 3, 2, 2, 1];

/** Arrows: does everything end at one place? */
export const toss = (n, rnd) => Array.from({ length: n }, () => Math.floor(rnd() * n));
export const end = (f) => { let now = new Set(f.keys()); for (let i = 0; i < f.length; i++) now = new Set([...now].map((x) => f[x])); return [...now]; };

/** The two mirrors of the squared paper, and the area that a point and its image span. */
export const mirrors = { diagonal: ([x, y]) => [y, x], flat: ([x, y]) => [x, -y] };
export const area = (v, w) => Math.abs(v[0] * w[1] - v[1] * w[0]);
