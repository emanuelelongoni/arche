// The mathematics of the pieces, without a page.
/** Random numbers in (0, 1] from a seed. */
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return (((t ^ (t >>> 14)) >>> 0) + 1) / 4294967296;
};
export const range = (n) => Array.from({ length: n }, (_, i) => i);

// Two machines
/** A number that is at least n with the chance 1/n. */
export const wait = (u) => Math.floor(1 / u);
export const die = (u) => Math.ceil(6 * u);
/** A running average that remembers enough of itself to be drawn against the logarithm of time. */
export const history = (draw) => {
  const h = { n: 0, sum: 0, top: 0, trace: [], last: 0 };
  h.step = (many) => {
    for (let i = 0; i < many; i++) {
      const x = draw(), before = h.sum / Math.max(1, h.n);
      h.n++;
      h.sum += x;
      h.last = x;
      if (x > h.top) h.top = x;
      const now = h.sum / h.n, old = h.trace.at(-1);
      if (!old || h.n >= old[0] * 1.012 || Math.abs(now - before) > 0.02 * Math.abs(before)) {
        if (old && old[0] < h.n - 1) h.trace.push([h.n - 1, before]);
        h.trace.push([h.n, now]);
      }
    }
    return h;
  };
  h.average = () => h.sum / h.n;
  return h;
};

// Coins
const logs = [0];
const logFactorial = (n) => {
  for (let i = logs.length; i <= n; i++) logs.push(logs[i - 1] + Math.log(i));
  return logs[n];
};
/** The chance of k heads in n tosses. */
export const heads = (n, k, p) => (p <= 0 ? +(k === 0) : p >= 1 ? +(k === n) : Math.exp(logFactorial(n) - logFactorial(k) - logFactorial(n - k) + k * Math.log(p) + (n - k) * Math.log(1 - p)));
/** The chance that the share of heads is off by at least e. */
export const outside = (n, p, e) => range(n + 1).reduce((s, k) => s + (Math.abs(k / n - p) >= e - 1e-12 ? heads(n, k, p) : 0), 0);
export const promise = (n, p, e) => Math.min(1, (p * (1 - p)) / (n * e * e));
export const curves = {
  corner: (x) => 0.12 + 1.5 * Math.abs(x - 0.5),
  stairs: (x) => {
    const y = 4 * x, k = Math.min(3, Math.floor(y)), t = Math.min(1, Math.max(0, (y - k - 0.3) / 0.4));
    return 0.1 + 0.2 * (k + t);
  },
  wave: (x) => 0.5 + 0.38 * Math.sin(3 * Math.PI * x),
};
export const bernstein = (f, n, x) => range(n + 1).reduce((s, k) => s + f(k / n) * heads(n, k, x), 0);

// The lamp
/** The next flash after minute m, for the chance 1/n in minute n. */
export const next = (m, u) => Math.floor(m / u) + 1;
/** The same for 1/n^2. Infinity if it stays dark. */
export const nextSquare = (m, u) => (u * (m + 1) <= m ? Infinity : Math.floor(m / (u * (m + 1) - m)) + 1);
export const flashes = (step, end, random) => {
  const out = [1];
  for (;;) {
    const n = step(out.at(-1), random());
    if (n > end) return out;
    out.push(n);
  }
};

// The gates
/** Heads minus half the tosses, after each toss. */
export const tosses = (n, random) => {
  const d = [0];
  for (let i = 1; i <= n; i++) d.push(d[i - 1] + (random() <= 0.5 ? 0.5 : -0.5));
  return d;
};
/** The numbers k for which the share after k^2 tosses is off by e or more. */
export const missed = (d, e) => range(Math.floor(Math.sqrt(d.length - 1))).map((i) => i + 1).filter((k) => Math.abs(d[k * k]) / (k * k) >= e - 1e-12);

// The pointer
export const hit = (u) => Math.tan(Math.PI * (u - 0.5));
export const median = (list) => {
  const s = Float64Array.from(list).sort(), m = s.length >> 1;
  return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2;
};

// The cut
const gamma = 0.5772156649015329;
/** 1 + 1/2 + ... + 1/b, also for a very large b. */
export const harmonic = (b) => {
  if (b < 200) return range(Math.floor(b)).reduce((s, i) => s + 1 / (i + 1), 0);
  return Math.log(b) + gamma + 1 / (2 * b);
};
/** n friends, a cut at b: the chance that somebody is cut off, the mean of a report, and the wobble compared with it. */
export const cut = (n, b) => {
  b = Math.max(1, Math.floor(b));
  const mean = harmonic(b + 1) - 1, square = b - mean;
  return { off: -Math.expm1(n * Math.log1p(-1 / (b + 1))), mean, wobble: Math.sqrt((square - mean * mean) / n) / mean };
};

// Quotients
export const quotients = (a, b, most = Infinity) => {
  const out = [];
  while (b && out.length < most) {
    out.push(a / b);
    [a, b] = [b, a % b];
  }
  return out;
};
/** The quotients that all numbers from a/c to b/c have in common. */
export const common = (a, b, c) => {
  const p = quotients(a, c), q = quotients(b, c);
  let i = 0;
  while (i < p.length - 1 && i < q.length - 1 && p[i] === q[i]) i++;
  return p.slice(0, i).map(Number);
};
const cubeRoot = (x) => {
  let r = 1n << BigInt(Math.ceil(x.toString(16).length * 4 / 3) + 1);
  for (;;) {
    const y = (2n * r + x / (r * r)) / 3n;
    if (y >= r) return r;
    r = y;
  }
};
const arctan = (m, one) => {
  let term = one / m, sum = term;
  for (let k = 3n, s = -1n; term; k += 2n, s = -s) sum += (s * (term /= m * m)) / k;
  return sum;
};
const bits = 3600n, one = 1n << bits;
/** Each number between 0 and 1 as its quotients a_1, a_2, ... */
export const numbers = {
  root: () => Array(1000).fill(2),
  e: () => range(1000).map((i) => (i % 3 === 1 ? (2 * (i + 2)) / 3 : 1)),
  pi: () => {
    const guard = 1n << 40n, p = (4n * (4n * arctan(5n, one * guard) - arctan(239n, one * guard))) / guard;
    return common(p - 2n, p + 2n, one).slice(1, 1001);
  },
  cube: () => {
    const r = cubeRoot(2n * one * one * one);
    return common(r, r + 1n, one).slice(1, 1001);
  },
  random: (random) => {
    let x = 0n;
    for (let i = 0n; i < bits; i += 16n) x = (x << 16n) | BigInt(Math.floor(random() * 65535.99));
    return common(x, x + 1n, one).slice(1, 1001);
  },
};
export const averages = (list) => {
  let s = 0;
  return list.map((a, i) => (s += a) / (i + 1));
};
