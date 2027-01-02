// What the pieces show, without the drawing.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);

// Three phones. Under both rules a phone holds three numbers, so that a message is a copy of them.
export const names = ["Ann", "Ben", "Cleo"];
export const fresh = () => ({ seen: [[0, 0, 0], [0, 0, 0], [0, 0, 0]], bought: 0, last: null });
export const buy = (s, i) => (s.seen[i][i]++, s.bought++, s);
export const deliver = (s, rule, { to, body }) => {
  s.seen[to] = s.seen[to].map((a, k) => (rule === "add" ? a + body[k] : Math.max(a, body[k])));
  return s;
};
export const send = (s, rule, from, to) => deliver(s, rule, (s.last = { from, to, body: [...s.seen[from]] }));
export const shown = (s) => s.seen.map((v) => v[0] + v[1] + v[2]);

// How many of the numbers 1, ..., n begin with the digit 1, and the same with the weights 1/k.
export const ones = (n) => {
  let c = 0;
  for (let p = 1; p <= n; p *= 10) c += Math.min(n, 2 * p - 1) - p + 1;
  return c;
};
export const share = (n) => ones(n) / n;
export const begins = (n) => String(n)[0] === "1";
/** The number at the place u between 0 and 1 on a scale from 1 to 99999 by powers of ten. */
export const placed = (u) => Math.max(1, Math.min(99999, Math.floor(10 ** (5 * u) + 1e-9)));

// Votes: some sets of places, and which answers fit together.
const prime = (n) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
export const sets = [
  ["the even numbers", (n) => n % 2 === 0],
  ["the multiples of 3", (n) => n % 3 === 0],
  ["the multiples of 6", (n) => n % 6 === 0],
  ["the numbers that begin with 1", begins],
  ["the numbers above 1000", (n) => n > 1000],
  ["the squares", (n) => Number.isInteger(Math.sqrt(n))],
  ["the primes", prime],
];
/** The patterns of belonging that occur for infinitely many numbers: found by looking from 1001 to 40000. */
export const patterns = [...new Set(range(39000, 1001).map((n) => sets.map(([, f]) => +f(n)).join("")))];
/** An answer for each set: 1 strong, 0 not strong, null not yet said. They fit if some pattern obeys all of them. */
export const fits = (said) => patterns.some((p) => said.every((v, i) => v === null || +p[i] === v));
/** What is left for the set i when the other answers stand. */
export const left = (said, i) => [0, 1].filter((v) => fits(said.map((w, j) => (j === i ? v : w))));

// Two numbers drawn up to bounds a and b: the chance that the first is smaller.
export const chance = (a, b) => {
  const k = Math.min(a, b);
  return (k * b - (k * (k + 1)) / 2) / (a * b);
};
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const rounds = (a, b, times, random) => {
  let ben = 0, ada = 0;
  for (let i = 0; i < times; i++) {
    const m = 1 + Math.floor(random() * a), n = 1 + Math.floor(random() * b);
    if (m < n) ben++;
    else if (n < m) ada++;
  }
  return { ada, ben, same: times - ada - ben };
};

// Colourings of the whole numbers, true is the dark colour.
const noise = range(400).map((i) => dice(1000 + i)() < 0.5);
export const colourings = {
  parity: ["Even and odd", (n) => n % 2 === 0],
  three: ["Multiples of 3 and the rest", (n) => n % 3 === 0],
  length: ["Digits in base two", (n) => n.toString(2).length % 2 === 1],
  none: ["Without a plan", (n) => noise[n % 400]],
};
export const sums = (xs) => {
  const out = [];
  for (let m = 1; m < 2 ** xs.length; m++) out.push(xs.filter((_, i) => (m >> i) & 1));
  return out.sort((a, b) => a.length - b.length || total(a) - total(b));
};
export const total = (xs) => xs.reduce((a, b) => a + b, 0);
export const oneColour = (f, xs) => new Set(sums(xs).map((s) => f(total(s)))).size < 2;

// The field: a walker gives a post [column, height] for each step; `gone` are posts one may take away so that the walker is outside again and again.
const diagonalWalk = (k) => {
  let d = 0;
  while (k > d) k -= ++d;
  return [k + 1, d - k + 1];
};
export const walkers = {
  up: ["Up one column", (k) => [4, k + 1], ([c]) => c === 4],
  low: ["Along the lowest posts", (k) => [k + 1, 1], ([, h]) => h === 1],
  slope: ["Along the diagonal", (k) => [k + 1, k + 1], ([c, h]) => c === h],
  all: ["Every post", diagonalWalk, ([c]) => c === 1],
};
