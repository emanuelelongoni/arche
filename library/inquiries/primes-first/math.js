// The mathematics of the pieces, without a page.
export const isPrime = (n) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
export const primesUpTo = (n) => {
  const out = [];
  for (let p = 2; p <= n; p++) if (isPrime(p)) out.push(p);
  return out;
};
/** Can n be built from these primes? */
export const built = (n, bricks) => {
  for (const p of bricks) while (n % p === 0) n /= p;
  return n === 1;
};
export const reach = (N, bricks) => {
  let c = 0;
  for (let n = 1; n <= N; n++) c += built(n, bricks);
  return c;
};
/** How often p occurs in n!. */
export const inFactorial = (n, p) => {
  let e = 0;
  for (let m = Math.floor(n / p); m; m = Math.floor(m / p)) e += m;
  return e;
};
export const lnFactorial = (n) => {
  let s = 0;
  for (let m = 2; m <= n; m++) s += Math.log(m);
  return s;
};
/** How often p occurs in the middle number of the row 2n. */
export const inMiddle = (n, p) => inFactorial(2 * n, p) - 2 * inFactorial(n, p);

/** The product without carrying. */
export const times = (a, b) => {
  let r = 0;
  for (; b; b >>= 1, a <<= 1) if (b & 1) r ^= a;
  return r;
};
export const size = (a) => 31 - Math.clz32(a);
/** The primes of the world without carrying, below 2^bits, as a set. */
export const plainPrimes = (bits) => {
  const lost = new Set(), out = new Set();
  for (let a = 2; a < 1 << bits; a++) {
    if (!lost.has(a)) out.add(a);
    if (!out.has(a)) continue;
    for (let b = 2; size(a) + size(b) < bits; b++) lost.add(times(a, b));
  }
  return out;
};
/** The number of these primes of each length up to n, from the law alone. */
export const countPlain = (n) => {
  const N = [0];
  for (let m = 1; m <= n; m++) {
    let s = 2 ** m;
    for (let d = 1; d < m; d++) if (m % d === 0) s -= d * N[d];
    N[m] = s / m;
  }
  return N;
};

export const shuffle = (n, random = Math.random) => {
  const a = [...Array(n).keys()];
  for (let i = n - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
};
export const cycles = (a) => {
  const seen = a.map(() => false), out = [];
  a.forEach((_, i) => {
    if (seen[i]) return;
    const c = [];
    for (let j = i; !seen[j]; j = a[j]) (seen[j] = true), c.push(j);
    out.push(c);
  });
  return out;
};

export const inTable = (N) => {
  const s = new Set();
  for (let a = 1; a <= N; a++) for (let b = a; b <= N; b++) s.add(a * b);
  return s;
};
/** The number of prime factors, with repetition, of 0, 1, ..., M. */
export const factorCounts = (M) => {
  const c = new Uint8Array(M + 1);
  for (let p = 2; p <= M; p++) {
    if (c[p]) continue;
    for (let q = p; q <= M; q *= p) for (let m = q; m <= M; m += q) c[m]++;
  }
  return c;
};
/** Shares by the number of prime factors: all numbers up to N², and the fields of the table. */
export const hills = (N) => {
  const c = factorCounts(N * N), all = Array(21).fill(0), one = Array(21).fill(0), fields = Array(21).fill(0);
  for (let m = 1; m <= N * N; m++) all[c[m]] += 1 / (N * N);
  for (let a = 1; a <= N; a++) one[c[a]] += 1 / N;
  one.forEach((x, i) => one.forEach((y, j) => x * y && (fields[i + j] += x * y)));
  return { all, fields };
};
