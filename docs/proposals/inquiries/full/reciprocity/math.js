// The mathematics of the pieces, without a page.
export const mod = (a, n) => ((a % n) + n) % n;
export const isPrime = (n) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
export const primes = (from, to) => Array.from({ length: to - from + 1 }, (_, i) => from + i).filter(isPrime);
/** The prime factors of |n|, each as often as it occurs. */
export const factors = (n) => {
  const list = [];
  for (n = Math.abs(n); n > 1; ) {
    let d = 2;
    while (d * d <= n && n % d) d++;
    if (n % d) d = n;
    list.push(d);
    n /= d;
  }
  return list;
};
/** The polynomials whose values are split into primes. */
export const values = {
  five: { name: "$x^2-5$", f: (x) => x * x - 5 },
  three: { name: "$x^2-3$", f: (x) => x * x - 3 },
  two: { name: "$x^2-2$", f: (x) => x * x - 2 },
  nine: { name: "$x^3-3x+1$", f: (x) => x ** 3 - 3 * x + 1 },
  cube: { name: "$x^3-2$", f: (x) => x ** 3 - 2 },
};
/** The smallest x >= 0 for which p divides f(x), or -1. */
export const root = (f, p) => {
  for (let x = 0; x < p; x++) if (mod(f(x), p) === 0) return x;
  return -1;
};
export const isSquare = (a, p) => root((x) => x * x - a, p) >= 0;

/** Multiplication by a on n cards: the place of the card x. */
export const shuffle = (a, n) => Array.from({ length: n }, (_, x) => mod(a * x, n));
export const crossings = (places) => {
  const list = [];
  for (let x = 0; x < places.length; x++) for (let y = x + 1; y < places.length; y++) if (places[x] > places[y]) list.push([x, y]);
  return list;
};
export const signOf = (places) => (crossings(places).length % 2 ? -1 : 1);
export const gcd = (a, b) => (b ? gcd(b, mod(a, b)) : Math.abs(a));

/** The three layouts: the card in the row i and the column j. */
export const lay = {
  rows: (m, n) => (i, j) => n * i + j,
  columns: (m, n) => (i, j) => i + m * j,
  diagonal: (m, n) => (i, j) => { let k = 0; while (k % m !== i || k % n !== j) k++; return k; },
};
/** The way of the cards from one layout to another, with the places numbered in reading order: list[place before] = place after. */
export const move = (from, to, m, n) => {
  const at = [], way = [];
  for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) at[lay[to](m, n)(i, j)] = n * i + j;
  for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) way[n * i + j] = at[lay[from](m, n)(i, j)];
  return way;
};

/** The three moves on s_n(a). Each gives the new pair and the sign that comes out, or null if it is not allowed. */
export const moves = {
  rest: ([a, n]) => (a >= n ? { pair: [a % n, n], sign: 1 } : null),
  two: ([a, n]) => (a > 0 && a % 2 === 0 ? { pair: [a / 2, n], sign: n % 8 === 1 || n % 8 === 7 ? 1 : -1 } : null),
  turn: ([a, n]) => (a % 2 === 1 && a > 1 ? { pair: [n, a], sign: a % 4 === 3 && n % 4 === 3 ? -1 : 1 } : null),
};
/** s_n(a) by the three moves, 0 if there is a common factor. */
export const sign = (a, n) => {
  let pair = [mod(a, n), n], s = 1;
  while (pair[0] > 1) {
    const step = moves.rest(pair) ?? moves.two(pair) ?? moves.turn(pair);
    s *= step.sign;
    pair = step.pair;
  }
  return pair[0] === 1 || pair[1] === 1 ? s : 0;
};
export const power = (a, k, n) => {
  let r = 1n, b = BigInt(a), m = BigInt(n);
  for (let e = BigInt(k); e; e >>= 1n) (e & 1n && (r = (r * b) % m)), (b = (b * b) % m);
  return Number(r);
};
/** The signs at the corners 1 to p - 1 after the q-th power: the sign of t comes to the corner qt. */
export const turned = (p, q) => {
  const at = [];
  for (let t = 1; t < p; t++) at[mod(q * t, p)] = sign(t, p);
  return at;
};
/** The sum of the corners with signs, as a point of the plane. */
export const total = (p, at) => at.reduce(([x, y], s, t) => [x + s * Math.cos((2 * Math.PI * t) / p), y + s * Math.sin((2 * Math.PI * t) / p)], [0, 0]);
