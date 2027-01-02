// The mathematics of the pieces, without a page.
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const mod = (x, n) => ((x % n) + n) % n;
const sum = (a) => a.reduce((s, x) => s + x, 0);

/** Beats in the round whose ball comes down together with another one. */
export const clash = (a) => a.map((x, i) => a.some((y, j) => j !== i && mod(i + x - j - y, a.length) === 0));
export const works = (a) => !clash(a).includes(true);
export const balls = (a) => sum(a) / a.length;
/** The beat i exchanges its landing with the next one. */
export const swap = (a, i) => {
  const b = [...a], k = (i + 1) % a.length;
  b[i] = a[k] + 1;
  b[k] = a[i] - 1;
  return b;
};
/** First g, then f. */
export const then_ = (g, f) => g.map((x, i) => x + f[mod(i + x, f.length)]);

/** The trick that a row of cards gives. */
export const trick = (cards) => cards.map((j, t) => {
  if (j === 0) return 0;
  for (let place = j, n = 1; ; n++) {
    const c = cards[(t + n) % cards.length];
    if (place === 1 && c > 0) return n;
    if (c >= place && place > 1) place--;
  }
});
/** The cards of a trick: how many balls in the air come down before the one that is thrown now. */
export const cardsOf = (a) => a.map((x, t) => {
  if (x === 0) return 0;
  let n = 1;
  for (let back = 1; back <= Math.max(...a); back++) {
    const y = a[mod(t - back, a.length)];
    if (y > back && y - back < x) n++;
  }
  return n;
});

/** A packet: cards from the top, each {name, up}. */
export const packet = (n) => Array.from({ length: n }, (_, i) => ({ name: i + 1, up: false }));
export const cut = (p, k) => [...p.slice(k), ...p.slice(0, k)];
export const turn = (p, k) => [...p.slice(0, k).reverse().map((c) => ({ ...c, up: !c.up })), ...p.slice(k)];
export const second = (p) => p.map((c, i) => (i % 2 ? { ...c, up: !c.up } : c));

/** The rings of x -> ax + c modulo m. */
export function rings(a, c, m) {
  const next = Array.from({ length: m }, (_, x) => mod(a * x + c, m)), seen = new Set(), out = [];
  for (let x = 0; x < m; x++) {
    if (seen.has(x)) continue;
    const r = [];
    for (let y = x; !seen.has(y); y = next[y]) seen.add(y), r.push(y);
    out.push(r);
  }
  return { next, rings: out };
}
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const single = (a, c, m) => {
  if (gcd(c, m) > 1 || (m % 4 === 0 && mod(a - 1, 4))) return false;
  for (let p = 2; p <= m; p++) if (m % p === 0 && Array.from({ length: p - 2 }, (_, i) => i + 2).every((d) => p % d) && mod(a - 1, p)) return false;
  return true;
};

/** Moves that the lamplighter at n needs to get home. */
export const home = (lit, n) => {
  const l = Math.max(0, ...lit.map((x) => -x)), r = Math.max(0, ...lit);
  return lit.length + l + r + Math.min(Math.abs(n + l) + r, Math.abs(r - n) + l);
};
