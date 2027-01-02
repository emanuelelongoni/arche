// What the pieces calculate and check.mjs tests.
/** Random numbers in [0, 1) that come back with the same seed. */
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

// ---- names
export const NAMES = 400, LAST = 60;
const children = (rnd) => { let k = 0; while (rnd() < 0.5) k++; return k; };
/** For each generation the number of people with each name. */
export const island = (seed) => {
  const rnd = dice(seed), all = [Array(NAMES).fill(1)];
  for (let g = 0; g < LAST; g++) all.push(all.at(-1).map((n) => { let s = 0; for (let i = 0; i < n; i++) s += children(rnd); return s; }));
  return all;
};
/** The chance that exactly k people bear the name in generation n. */
export const chance = (n, k) => (k === 0 ? n / (n + 1) : n === 0 ? (k === 1 ? 1 : 0) : Math.exp((k - 1) * Math.log(n) - (k + 1) * Math.log(n + 1)));
/** The chance that more than k people bear it, and the mean of min(f_n, M). */
export const more = (n, k) => (n === 0 ? (k < 1 ? 1 : 0) : (n / (n + 1)) ** k / (n + 1));
export const under = (n, M) => { let s = 0; for (let k = 0; k < M; k++) s += more(n, k); return s; };

// ---- the account: a hill that stays and one that runs
export const stay = (x) => Math.exp(-x * x);
const thin = (s) => Math.exp(2 * s);
/** Each way tells the place of the second hill and by how much it is narrower; its p-th power keeps its area. */
export const ways = {
  side: { name: "To the side", at: (s) => s, k: () => 1 },
  up: { name: "Upwards", at: () => 0.5, k: thin },
};
export const run = (way, x, s, p) => { const k = ways[way].k(s); return 0.9 * k ** (1 / p) * Math.exp(-((k * (x - ways[way].at(s))) ** 2)); };
/** The integrals of the p-th powers, for p = 1, 2, 3; the mixed terms in the variable of the second hill. */
export const account = (way, s, p) => {
  const N = 4000, d = 16 / N, k = ways[way].k(s), c = ways[way].at(s), kept = Math.sqrt(Math.PI / p), gone = 0.9 ** p * Math.sqrt(Math.PI / p);
  let mixed = 0;
  for (let j = 1; j < p; j++) for (let i = 0; i < N; i++) { const u = -8 + (i + 0.5) * d; mixed += p * stay(c + u / k) ** (p - j) * (0.9 * Math.exp(-u * u)) ** j * k ** (j / p - 1) * d; }
  return { all: kept + gone + mixed, kept, gone };
};

// ---- birthdays
/** (1 + x/n)^n e^{-x}, and the same through the glass x = t sqrt(n). */
export const bare = (n, x) => (1 + x / n <= 0 ? 0 : Math.exp(n * Math.log1p(x / n) - x));
export const glass = (n, t) => bare(n, t * Math.sqrt(n));
export const people = (n) => { let s = 0, p = 1; for (let k = 0; k <= n; k++) (s += p), (p *= (n - k) / n); return s; };

// ---- the newspaper: a ball in the light, on the square [0, 1]^2; the shade is the share of black
export const shade = (x, y) => {
  const u = (x - 0.5) / 0.4, v = (y - 0.47) / 0.4, r = u * u + v * v;
  if (r < 1) return 0.9 - 0.84 * Math.max(0, (-u - v + 1.2 * Math.sqrt(1 - r)) / Math.sqrt(3.44));
  const a = (x - 0.62) / 0.42, b = (y - 0.9) / 0.08;
  return a * a + b * b < 1 ? 0.55 : 0.12;
};
/** Half the side of the black square or the radius of the dot in a cell of side 1 with share s. */
export const radius = (s) => Math.sqrt(s / Math.PI);
export const black = (n, x, y) => {
  const i = Math.floor(x * n), j = Math.floor(y * n), s = shade((i + 0.5) / n, (j + 0.5) / n), dx = x * n - i - 0.5, dy = y * n - j - 0.5;
  // dark cells carry a white dot on black, so that no dot leaves its cell
  return s <= 0.5 ? dx * dx + dy * dy < s / Math.PI : dx * dx + dy * dy >= (1 - s) / Math.PI;
};
export const inFrame = (f, cx, cy, side, N = 300) => { let s = 0; for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) s += +f(cx + side * ((i + 0.5) / N - 0.5), cy + side * ((j + 0.5) / N - 0.5)); return s / N / N; };

// ---- the walk from 1
export const rows = {
  odd: { name: "$\\frac13, \\frac15, \\frac17, \\dots$", a: (k) => 1 / (2 * k + 1), tex: (k) => `\\frac1{${2 * k + 1}}` },
  all: { name: "$\\frac12, \\frac13, \\frac14, \\dots$", a: (k) => 1 / (k + 1), tex: (k) => `\\frac1{${k + 1}}` },
  halves: { name: "$\\frac12, \\frac14, \\frac18, \\dots$", a: (k) => 2 ** -k, tex: (k) => `\\frac1{${2 ** k}}` },
};
/** The chance that 1 + sum a_k u_k < 0: the corner formula with all its signs. */
export const past = (a) => {
  const n = a.length, e = a.reduce((s, v) => s + v, 0) - 1;
  if (e <= 1e-12) return 0;
  let v = 0;
  for (let m = 0; m < 2 ** n; m++) {
    let t = e, sg = 1;
    for (let k = 0; k < n; k++) if ((m >> k) & 1) (t -= 2 * a[k]), (sg = -sg);
    if (t > 0) v += sg * t ** n;
  }
  for (let k = 0; k < n; k++) v /= 2 * a[k] * (k + 1);
  return v;
};

// ---- two rings
export const CELLS = 72;
export const ring = { outer: [], inner: [] };
{
  const rnd = dice(12);
  for (const [k, share] of [["outer", 36], ["inner", 24]]) {
    const row = Array(CELLS).fill(0);
    let left = share;
    while (left > 0) { const i = Math.floor(rnd() * CELLS), l = 1 + Math.floor(rnd() * 5); for (let j = 0; j < l && left > 0; j++) if (!row[(i + j) % CELLS]) (row[(i + j) % CELLS] = 1), left--; }
    ring[k] = row;
  }
}
/** The share of the rim with colour on colour when the inner ring is turned by t cells. */
export const meet = (t) => {
  const w = Math.floor(t), r = t - w, at = (k) => ring.outer.reduce((s, v, i) => s + v * ring.inner[(((i - k) % CELLS) + CELLS) % CELLS], 0) / CELLS;
  return (1 - r) * at(w) + r * at(w + 1);
};
