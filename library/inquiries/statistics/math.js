// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
/** Random numbers in (0, 1] from a seed. */
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return (((t ^ (t >>> 14)) >>> 0) + 1) / 4294967296;
};
export const choose = (n, k) => (k < 0 || k > n ? 0 : range(k).reduce((c, i) => (c * (n - i)) / (i + 1), 1));

// The box
/** `k` different tickets from 1 to N, in the order in which they are drawn. */
export const draw = (N, k, u) => {
  const got = [];
  while (got.length < k) {
    const t = Math.ceil(u() * N);
    if (!got.includes(t)) got.push(t);
  }
  return got;
};
export const rules = {
  average: (t) => (2 * t.reduce((a, b) => a + b, 0)) / t.length - 1,
  largest: (t) => (Math.max(...t) * (t.length + 1)) / t.length - 1,
};
/** The typical errors of the two rules over many boxes, each with its own size. */
export const contest = (boxes, size, u) => {
  let a = 0, l = 0;
  for (let i = 0; i < boxes; i++) {
    const N = size(), t = draw(N, 4, u);
    a += (rules.average(t) - N) ** 2;
    l += (rules.largest(t) - N) ** 2;
  }
  return { average: Math.sqrt(a / boxes), largest: Math.sqrt(l / boxes) };
};

// Two dice
export const totals = range(11).map((i) => i + 2);
const pair = (face) => totals.map((t) => range(6).reduce((s, i) => s + face(i + 1) * face(t - i - 1), 0));
export const price = pair((f) => (f >= 1 && f <= 6 ? 1 / 6 : 0));
export const worth = pair((f) => (f === 6 ? 0.5 : f >= 1 && f <= 5 ? 0.1 : 0));
export const basket = (set) => set.reduce((s, t) => [s[0] + price[t - 2], s[1] + worth[t - 2]], [0, 0]);

// Watching
export const FROM = 20;
const logs = [0];
const logFactorial = (n) => {
  for (let i = logs.length; i <= n; i++) logs.push(logs[i - 1] + Math.log(i));
  return logs[n];
};
/** The logarithm of the learner's fortune after n tosses with k heads. */
export const learner = (n, k) => n * Math.LN2 - Math.log(n + 1) - (logFactorial(n) - logFactorial(k) - logFactorial(n - k));
/** How far the lead must be, in units of the root of n, before the learner has 20 euros. */
export const learnerBar = (n) => {
  let low = 0, high = Math.sqrt(n);
  const log = (z) => {
    const k = (n + z * Math.sqrt(n)) / 2, a = Math.floor(k), f = k - a;
    return a >= n ? learner(n, n) : (1 - f) * learner(n, a) + f * learner(n, a + 1);
  };
  for (let i = 0; i < 40; i++) {
    const z = (low + high) / 2;
    if (log(z) < Math.log(20)) low = z;
    else high = z;
  }
  return high;
};
/** One fair coin, looked at after each toss from the 20th on. `trace` holds the size of the lead over the root of n, `over` the first moment above the usual bar, `rich` the first with 20 euros. */
export const watcher = (T, u) => {
  let s = 0, over = 0, rich = 0;
  const trace = [];
  let mark = FROM, worst = 0;
  for (let n = 1; n <= T; n++) {
    s += u() <= 0.5 ? 1 : -1;
    if (!rich && learner(n, (n + s) / 2) >= Math.log(20)) rich = n;
    if (n < FROM) continue;
    const z = Math.abs(s) / Math.sqrt(n);
    if (!over && z >= 1.96) over = n;
    worst = Math.max(worst, z);
    if (n >= mark) {
      trace.push([n, worst]);
      worst = 0;
      mark = Math.max(n + 1, n * 1.025);
    }
  }
  return { trace, over, rich };
};

// Rows and columns
/** The chance that the largest of four tickets is at most m, in a box with N. */
export const atMost = (m, N) => choose(m, 4) / choose(N, 4);
export const allowed = (m, N, alpha) => m <= N && atMost(m, N) > alpha;
export const column = (m, alpha) => {
  let N = m;
  while (allowed(m, N + 1, alpha)) N++;
  return [m, N];
};
/** The smallest result that does not count against N. */
export const rowFrom = (N, alpha) => range(N + 1).find((m) => m >= 4 && allowed(m, N, alpha));

// Weighed boxes
export const priors = {
  printer: (N) => (N >= 30 && N <= 100 ? 1 : 0),
  wide: (N) => (N >= 4 && N <= 1000 ? 1 : 0),
  small: (N) => (N >= 4 && N <= 1000 ? 1 / N ** 2 : 0),
};
/** The chances of the sizes up to 1000 after `k` tickets with the largest `m`. */
export const posterior = (prior, k, m) => {
  const w = range(1001).map((N) => (N < Math.max(m, k) ? 0 : prior(N) / Math.exp(logFactorial(N) - logFactorial(k) - logFactorial(N - k) - (logFactorial(Math.max(m, k)) - logFactorial(k) - logFactorial(Math.max(m, k) - k)))));
  const all = w.reduce((a, b) => a + b, 0);
  return w.map((x) => x / all);
};
/** The smallest and the largest size after 2.5% have been cut off at each side, as far as this is possible. */
export const middle = (p) => {
  let s = 0, a = -1, b = 0;
  p.forEach((x, N) => {
    s += x;
    if (a < 0 && s > 0.025) a = N;
    if (s < 0.975) b = N + 1;
  });
  return [a, Math.max(a, b)];
};

// Two machines
export const coin = (u) => {
  const c = u();
  return () => +(u() < c);
};
export const urn = (u) => {
  let white = 1, all = 2;
  return () => {
    const w = +(u() * all <= white);
    white += w;
    all++;
    return w;
  };
};

// The staircase
export const sources = {
  tame: (u) => u(),
  trap: (u) => (u() <= 1e-4 ? 1e6 : u()),
};
/** The largest distance between the staircase of the sample and the line F(t) = t on the numbers from 0 to 1. A trap counts as above 1. */
export const gap = (sorted) => {
  const n = sorted.length;
  let worst = 0;
  sorted.forEach((x, i) => {
    const F = Math.min(1, x);
    worst = Math.max(worst, x > 1 ? 1 - i / n : 0, Math.abs(F - i / n), x > 1 ? 0 : Math.abs((i + 1) / n - F));
  });
  return worst;
};
