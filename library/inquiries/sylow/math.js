// What the pieces calculate. Nothing here touches the page.
export const upto = (n) => Array.from({ length: n }, (_, i) => i);
export const mod = (a, n) => ((a % n) + n) % n;

// glasses: lists of 0 and 1 (or positions modulo p)
export const alike = (x) => x.every((v) => v === x[0]);
export const turned = (x, i) => x.map((_, k) => x[mod(k - i, x.length)]);
export const plus = (x, y, p = 2) => x.map((v, i) => mod(v + y[i], p));
/** The difference pattern of a ring, modulo p. */
export const D = (x, p = 2) => plus(turned(x, 1), x.map((v) => mod(-v, p)), p);
/** The list for n = p^k things: up the stairs, p - 1 times the new pattern, with the lower list before, between and after. */
export const list = (n, p = 2) => {
  // patterns with D^j = 0 but D^(j-1) not: 1, ..., binomials
  const up = [];
  let x = [...Array(n - 1).fill(0), 1];
  for (let j = 0; j < n; j++) up.unshift(x), (x = D(x, p));
  return up.slice(1).reduce((L, w) => upto(p - 1).reduce((M) => [...M, w, ...L], L), []);
};

/** One step of the game with whole numbers in a ring. */
export const step = (r) => r.map((v, i) => Math.abs(v - r[(i + 1) % r.length]));

/** The same bracket has the same name, however it is written down. */
export const bracket = (l) => {
  if (l.length === 1) return `${l[0]}`;
  const h = l.length / 2;
  return `(${[bracket(l.slice(0, h)), bracket(l.slice(h))].sort().join(" ")})`;
};
/** The same tables of three, in a circle of three. */
export const seating = (l) => {
  const least = (a) => a.map((_, i) => [...a.slice(i), ...a.slice(0, i)].join("|")).sort()[0];
  return least(upto(3).map((t) => least(l.slice(3 * t, 3 * t + 3)).replaceAll("|", "")));
};

export const permutations = (n) => (n ? permutations(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
export const after = (g, h) => h.map((x) => g[x]);
export const inverse = (g) => {
  const r = [];
  g.forEach((x, i) => (r[x] = i));
  return r;
};
export const power = (g, k) => upto(k).reduce((a) => after(g, a), upto(g.length));
export const cycles = (g) => {
  const seen = new Set(), out = [];
  g.forEach((_, i) => {
    const c = [];
    for (let j = i; !seen.has(j); j = g[j]) seen.add(j), c.push(j);
    if (c.length) out.push(c);
  });
  return out;
};
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const order = (g) => cycles(g).reduce((m, c) => (m * c.length) / gcd(m, c.length), 1);
export const primes = (n) => {
  const out = [];
  for (let p = 2; n > 1; p++) while (n % p === 0) (n /= p), out.at(-1)?.[0] === p ? out.at(-1)[1]++ : out.push([p, 1]);
  return out;
};
export const full = (n, p) => (n % p ? 1 : p * full(n / p, p));
/** The part of g for the prime p, and the power of g that it is. */
export const part = (g, p) => {
  const r = order(g), q = full(r, p), m = r / q;
  let s = m;
  while (s % q !== 1 % q) s += m;
  return { g: power(g, s), s, q };
};

/** Prime powers that all leave the remainder 1 on division by p, with product n; or null. */
export const made = (n, p) => {
  const parts = [];
  for (const [q, e] of primes(n)) {
    let f = 1;
    while (q ** f % p !== 1) if (++f > e) return null;
    if (e % f) return null;
    for (let i = 0; i < e / f; i++) parts.push(q ** f);
  }
  return parts;
};
