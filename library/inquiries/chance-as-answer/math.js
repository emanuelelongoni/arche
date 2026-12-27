// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const sum = (l) => l.reduce((a, b) => a + b, 0);
/** Random numbers in (0, 1] from a seed. */
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return (((t ^ (t >>> 14)) >>> 0) + 1) / 4294967296;
};
export const S = (t) => 1 / (1 + Math.exp(-t));

// Seventy days: the days on which the second forecaster sees rain coming, and the rain itself
const bold = [3, 4, 9, 14, 15, 16, 22, 27, 28, 33, 38, 39, 40, 46, 51, 52, 57, 62, 63, 68], missed = [27, 46, 57, 14], surprise = [6, 19, 36, 48, 65];
export const DAYS = range(70);
export const rain = DAYS.map((d) => +((bold.includes(d) && !missed.includes(d)) || surprise.includes(d)));
export const forecasters = {
  first: DAYS.map(() => 0.3),
  second: DAYS.map((d) => (bold.includes(d) ? 0.8 : 0.1)),
  third: DAYS.map((d) => (bold.includes(d) ? 1 : 0)),
};
/** For each forecast that was used: [forecast, number of days, days with rain]. */
export const promises = (q, x) => [...new Set(q)].sort((a, b) => a - b).map((v) => [v, q.filter((w) => w === v).length, sum(x.filter((_, i) => q[i] === v))]);

// Charges
export const charges = {
  distance: (q, x) => Math.abs(x - q),
  square: (q, x) => (x - q) ** 2,
  log: (q, x) => -Math.log(x ? q : 1 - q),
};
export const meanCharge = (rule, p, q) => (p > 0 ? p * charges[rule](q, 1) : 0) + (p < 1 ? (1 - p) * charges[rule](q, 0) : 0);

// Signs
/** The chance after a sign that has the chance a if the thing is true and b if not. */
export const after = (p, a, b) => (p * a) / (p * a + (1 - p) * b);

// The study: a table [[ill with dust, ill without], [healthy with, healthy without]]
export const COUNTRY = [[60, 40], [199940, 799960]];
/** What enters the study: the share s of the ill, of those with dust `extra` times as often, and `healthy` healthy people. */
export const study = ([ill, well], s, healthy, extra = 1) => [[ill[0] * s * extra, ill[1] * s], well.map((n) => (n * healthy) / (well[0] + well[1]))];
export const measures = ([[A, B], [C, D]]) => ({ withDust: A / (A + C), without: B / (B + D), chances: (A * (B + D)) / (B * (A + C)), odds: (A * D) / (B * C) });

// The curve
/** Logarithm of the chance of the answers y at the places x. */
export const logChance = (x, y, a, b) => -sum(x.map((v, i) => Math.log1p(Math.exp((y[i] ? -1 : 1) * (a + b * v)))));
/** Is there a cut with all the yes on one side and all the no on the other, where both may lie on the cut? */
export const cut = (x, y) => {
  const yes = x.filter((_, i) => y[i]), no = x.filter((_, i) => !y[i]);
  return !yes.length || !no.length || Math.max(...no) <= Math.min(...yes) || Math.max(...yes) <= Math.min(...no);
};
/** The best a and b, or null. */
export const best = (x, y) => {
  if (cut(x, y)) return null;
  let a = 0, b = 0;
  for (let k = 0; k < 200; k++) {
    const p = x.map((v) => S(a + b * v)), w = p.map((v) => v * (1 - v)), g = sum(p.map((v, i) => y[i] - v)), h = sum(p.map((v, i) => x[i] * (y[i] - v)));
    const A = sum(w), B = sum(w.map((v, i) => v * x[i])), C = sum(w.map((v, i) => v * x[i] ** 2)), D = A * C - B * B;
    let da = (C * g - B * h) / D, db = (A * h - B * g) / D, step = 1;
    while (step > 1e-9 && logChance(x, y, a + step * da, b + step * db) < logChance(x, y, a, b) - 1e-13) step /= 2;
    a += step * da;
    b += step * db;
    if (Math.abs(g) + Math.abs(h) < 1e-11) break;
  }
  return [a, b];
};

// The bent die
export const FACES = [1, 2, 3, 4, 5, 6];
export const lnZ = (t) => Math.log(sum(FACES.map((x) => Math.exp(t * x))));
export const faces = (t) => FACES.map((x) => Math.exp(t * x - lnZ(t)));
export const mean = (t) => sum(faces(t).map((p, i) => p * FACES[i]));
export const parameter = (m) => {
  let lo = -60, hi = 60;
  for (let k = 0; k < 200; k++) mean((lo + hi) / 2) < m ? (lo = (lo + hi) / 2) : (hi = (lo + hi) / 2);
  return (lo + hi) / 2;
};

// Players. `won[i][j]` is how often i beat j.
/** The players whom i has beaten, and whom they have beaten, and so on, with i. */
const below = (won, i) => {
  const got = [i];
  for (const k of got) won[k].forEach((w, j) => w && !got.includes(j) && got.push(j));
  return got;
};
/** A group that has won against the others and never lost against them, or null. */
export const unbeaten = (won) => {
  const n = won.length;
  for (const i of range(n)) {
    // all who can reach i by wins: nobody outside has beaten one of them
    const group = range(n).filter((k) => below(won, k).includes(i));
    if (group.some((k) => won[k].some((w, j) => w && !group.includes(j)))) return group;
  }
  return null;
};
/** The best strengths, with the sum 1, or null. For players who are all connected by games. */
export const strengths = (won) => {
  if (unbeaten(won)) return null;
  const n = won.length, W = won.map(sum);
  let r = W.map(() => 1 / n);
  for (let k = 0; k < 20000; k++) {
    const next = r.map((v, i) => W[i] / sum(range(n).map((j) => (j === i ? 0 : (won[i][j] + won[j][i]) / (v + r[j]))))), s = sum(next), now = next.map((v) => v / s), off = Math.max(...now.map((v, i) => Math.abs(v - r[i])));
    r = now;
    if (off < 1e-14) break;
  }
  return r;
};

// The forecaster who knows nothing. The forecasts are 0/N, ..., N/N.
export const N = 10;
export const books = () => ({ T: 0, n: range(N + 1).map(() => 0), rain: range(N + 1).map(() => 0) });
export const account = (b, i) => b.rain[i] - (b.n[i] * i) / N;
/** The forecasts among which the coin decides: [[index, chance], ...]. */
export const coin = (b) => {
  const d = range(N + 1).map((i) => account(b, i)), zero = d.findIndex((v) => Math.abs(v) < 1e-9);
  if (zero >= 0) return [[zero, 1]];
  const i = range(N).find((k) => d[k] > 0 && d[k + 1] < 0), s = d[i] - d[i + 1];
  return [[i, -d[i + 1] / s], [i + 1, d[i] / s]];
};
/** The likelier of the two, always the same for the same past: a forecaster without a coin. */
export const noCoin = (b) => [[coin(b).reduce((x, y) => (y[1] > x[1] ? y : x))[0], 1]];
export const day = (b, plan, x, u) => {
  const i = plan.length === 1 || u() <= plan[0][1] ? plan[0][0] : plan[1][0];
  b.T++;
  b.n[i]++;
  b.rain[i] += x;
  return i;
};
/** What a weather does that knows the plan of the forecaster: rain if the forecast is small on average. */
export const spite = (plan) => +(sum(plan.map(([i, p]) => (i * p) / N)) < 0.5);
export const miss = (b) => (b.T ? sum(range(N + 1).map((i) => Math.abs(account(b, i)))) / b.T : 0);
