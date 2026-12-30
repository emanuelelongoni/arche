// The mathematics of the pieces, without a page.
export const show = (x, d = 3) => x.toFixed(d).replace("-", "−");
/** A number in words with four figures or as a power of ten. */
export function big(x) {
  if (x === 0) return "0";
  if (x >= 0.001 && x < 1e5) return x >= 100 ? x.toFixed(0) : x >= 1 ? x.toFixed(2) : x.toFixed(4);
  const e = Math.floor(Math.log10(x)), m = (x / 10 ** e).toFixed(1);
  return m === "10.0" ? `10^{${e + 1}}` : `${m} \\cdot 10^{${e}}`;
}
const percent = (x) => (x > 0.9999 && x < 1 ? "more than $99.99$ per cent" : x > 0 && x < 0.0001 ? "less than $0.01$ per cent" : `$${(100 * x).toFixed(2)}$ per cent`);
export { percent };

// last: 1^m + 2^m + … + n^m, divided by the last term, counted from the end
export const terms = (n, m) => Array.from({ length: n }, (_, j) => Math.exp(m * Math.log1p(-j / n)));
export function lastWords(n, m, kept) {
  const t = terms(n, m), all = t.reduce((a, b) => a + b, 0), some = t.slice(0, kept).reduce((a, b) => a + b, 0);
  return `The sum of the ${m === n ? "" : `$${m}$th `}powers${m === n ? ` with the exponent $${n}$` : ""} is $${show(all, 4)}$ times its last term. ${kept === 1 ? "The last term has" : `The last ${kept} terms have`} ${percent(some / all)} of it.`;
}

// friends: groups that throw coins, and the rounds after which all in a group have the same number of heads
export const wait = (r) => Array.from({ length: r }, () => 0);
export function round(heads, coin) {
  for (let i = 0; i < heads.length; i++) heads[i] += coin();
  return heads.every((h) => h === heads[0]);
}
const NAMES = { 2: "two friends", 3: "three friends", 4: "four friends" };
export const friendWords = (n, met) => (n ? `After $${n}$ rounds: ${[2, 3, 4].map((r, i) => `${NAMES[r]} were equal ${met[i].length === 0 ? "never" : met[i].length === 1 ? "once" : `$${met[i].length}$ times`}`).join(", ")}.` : "Nobody has thrown yet.");

// money: heads × 1.5, tails × 0.6
const lf = [0];
const logFact = (n) => {
  while (lf.length <= n) lf.push(lf.at(-1) + Math.log(lf.length));
  return lf[n];
};
/** The chance for k heads in n throws of a coin with the chance p for heads. */
export const chance = (n, k, p) => Math.exp(logFact(n) - logFact(k) - logFact(n - k) + k * Math.log(p) + (n - k) * Math.log(1 - p));
export const people = (n) => Array.from({ length: n + 1 }, (_, k) => chance(n, k, 0.5));
export const money = (n) => Array.from({ length: n + 1 }, (_, k) => chance(n, k, 5 / 7));
const tail = (a, k) => a.slice(k).reduce((x, y) => x + y, 0);
export function moneyWords(n, k) {
  const each = Math.exp(k * Math.log(1.5) + (n - k) * Math.log(0.6)), a = Math.min(1, tail(people(n), k)), b = Math.min(1, tail(money(n), k));
  const share = (x) => (x < 1e-4 ? `$${big(x)}$ of` : k ? `${percent(x)} of` : "all");
  return `With ${k} heads in ${n} rounds one has $${big(each)}$ coins. Those with at least ${k} heads are ${share(a)} the people, and on average they hold ${share(b)} the money.`;
}

// spot: the angle is π times the number of half turns, s/(Lz)
/** The chain of arrows from the half turn `from` on; rings of odd number may be covered, and it may stop at `to`. The radius of the circle is 1 at the beginning. */
export function chain(from, { covered = false, to = 60, fade = 0.08, step = 0.02 } = {}) {
  const pts = [[0, 0]];
  let x = 0, y = 0;
  for (let u = from; u < to - 1e-9; u += step) {
    const m = u + step / 2, a = Math.PI * m, l = Math.PI * step * Math.exp(-fade * (m - from));
    if (covered && Math.floor(m) % 2) continue;
    (x += l * Math.cos(a)), (y += l * Math.sin(a)), pts.push([x, y]);
  }
  return pts;
}
export const far = (pts) => Math.hypot(...pts.at(-1));
/** What the reader sees: a disc that covers `disc` half turns, or N open rings. The end is the exact one, without fading. */
export const spotWords = (disc) => `${disc ? `The disc covers the first $${show(disc, 1)}$ half turns, a radius of $${show(Math.sqrt(disc / 2), 2)}$ millimetres at one metre.` : "There is no disc."} From the beginning of the chain to its end it is one radius of the circle. The middle of the screen is as bright as with free light.`;
export const ringWords = (n) => `${n === 1 ? "One region is open, the hole in the middle" : `$${n}$ regions are open`}. The chain is $${2 * n}$ radii long, and the middle is $${4 * n * n}$ times as bright as with free light.`;

// duck: a place at the angle β behind the duck
export const EDGE = Math.asin(1 / 3);
/** The directions θ of the waves that pass at the angle β, the long wave first. */
export function waves(beta) {
  const t = Math.tan(beta), d = 1 - 8 * t * t;
  if (Math.abs(beta) < 1e-9) return [0];
  if (d < -1e-9) return [];
  const r = Math.sqrt(Math.max(0, d));
  return r < 1e-4 ? [Math.atan(1 / Math.SQRT2)] : [Math.atan((1 - r) / (4 * t)), Math.atan((1 + r) / (4 * t))];
}
export const waveLength = (theta, V) => (2 * Math.PI * V * V * Math.cos(theta) ** 2) / 9.81;
const deg = (a) => (a * 180) / Math.PI, metres = (l) => (l < 1 ? `$${(100 * l).toFixed(1)}$ centimetres` : `$${l.toFixed(1)}$ metres`);
export function duckWords(beta, V) {
  const w = waves(beta), at = `You are $${show(deg(beta), 1)}°$ from the way of the duck. `;
  if (!w.length) return `${at}No wave stands still here. The water is calm.`;
  if (w.length === 1) return `${at}${beta < 1e-9 ? "Behind the duck, exactly on its way, one sees only the long wave," : "Here the two waves have become one,"} ${metres(waveLength(w[0], V))} from crest to crest.`;
  return `${at}Two waves pass: a long one with ${metres(waveLength(w[0], V))} from crest to crest, and a short one with ${metres(waveLength(w[1], V))}.`;
}
/** A crest of the pattern, n waves behind the duck, as points (behind, to the side) in units of the longest wave. */
export const crest = (n, steps = 60) => Array.from({ length: 2 * steps + 1 }, (_, i) => {
  const th = ((i - steps) / steps) * 1.45, c = Math.cos(th), s = Math.sin(th);
  return [n * c * (1 + s * s), n * c * c * s];
});

// planet: the light of the star behind an opening, divided by the light in its own direction
const SIGMA = 0.2;
export const openings = {
  clear: { name: "clear", f: () => 1, F: (l) => Math.sin(l) / l },
  corner: { name: "$1 - |x|$", f: (x) => 1 - Math.abs(x), F: (l) => (2 * (1 - Math.cos(l))) / (l * l) },
  square: { name: "$(1 - x^2)^2$", f: (x) => (1 - x * x) ** 2, F: (l) => (15 * ((3 - l * l) * Math.sin(l) - 3 * l * Math.cos(l))) / l ** 5 },
  smooth: { name: "$e^{-1/(1 - x^2)}$", f: (x) => (Math.abs(x) < 1 ? Math.exp(1 - 1 / (1 - x * x)) : 0) },
  bell: { name: "cut bell", f: (x) => Math.exp((-x * x) / (2 * SIGMA * SIGMA)) },
};
/** Simpson's rule with 2N parts, enough for |λ| up to 700. */
function area(g, N = 3000) {
  let s = g(-1) + g(1);
  for (let i = 1; i < 2 * N; i++) s += (i % 2 ? 4 : 2) * g(-1 + i / N);
  return s / (3 * N);
}
for (const o of [openings.smooth, openings.bell]) {
  const all = area(o.f);
  o.F = (l) => area((x) => o.f(x) * Math.cos(l * x)) / all;
}
export const TOP = 700, PLANET = 1e-10;
/** For each whole λ the brightest light of the star from there on, near λ: the largest value over one wave. */
const cache = {};
export function light(kind) {
  if (cache[kind]) return cache[kind];
  const raw = [];
  for (let i = 0; i <= 2 * (TOP + 4); i++) raw.push(i ? openings[kind].F(i / 2) ** 2 : 1);
  const top = [];
  for (let l = 0; l <= TOP; l++) top.push(Math.max(...raw.slice(Math.max(0, 2 * l - 6), 2 * l + 7)));
  return (cache[kind] = top);
}
/** From which λ on the star is weaker than the planet. */
export const from = (kind) => {
  const t = light(kind);
  let l = TOP;
  while (l >= 0 && t[l] < PLANET) l--;
  return l === TOP ? null : l + 1;
};
export function planetWords(kind, l) {
  const s = light(kind)[l], q = s / PLANET;
  return `At $\\lambda = ${l}$ the light of the star is $${big(s)}$ of its full light. ${q > 1 ? `That is $${big(q)}$ times as bright as the planet, which is lost in it.` : "The planet is brighter. There it is!"}`;
}

// shell: points whose n coordinates come from the bell
export const bell = (rnd) => Math.sqrt(-2 * Math.log(1 - rnd())) * Math.cos(2 * Math.PI * rnd());
export function distance(n, rnd) {
  let s = 0;
  for (let i = 0; i < n; i++) s += bell(rnd) ** 2;
  return Math.sqrt(s);
}
/** The weight r^(n−1) e^(−r²/2) with area 1. */
export function weight(n, r) {
  if (r <= 0) return n === 1 ? Math.sqrt(2 / Math.PI) : 0;
  return Math.exp((n - 1) * Math.log(r) - (r * r) / 2 - (n / 2 - 1) * Math.LN2 - logGammaHalf(n));
}
/** ln Γ(n/2). */
export function logGammaHalf(n) {
  let s = n % 2 ? Math.log(Math.PI) / 2 : 0;
  for (let k = n % 2 ? 1 : 2; k < n; k += 2) s += Math.log(k / 2);
  return s;
}
export function shellWords(n, all) {
  if (!all.length) return `In ${n === 1 ? "one dimension" : `${n} dimensions`}. The most crowded place is at the distance $0$. Throw!`;
  const mean = all.reduce((a, b) => a + b, 0) / all.length;
  return `$${all.length}$ points in ${n === 1 ? "one dimension" : `${n} dimensions`}: the nearest is $${show(Math.min(...all), 2)}$ away from the middle, the furthest $${show(Math.max(...all), 2)}$, on average $${show(mean, 2)}$. And $\\sqrt{${n}} = ${show(Math.sqrt(n), 2)}$.`;
}
