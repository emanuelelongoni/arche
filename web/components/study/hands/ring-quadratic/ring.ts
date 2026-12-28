// The numbers x + yθ with whole x and y, where θ² = tθ − k and t² < 4k. For t = 0 and k = 1 these are the Gaussian integers.

export type Num = [number, number];
export type Ring = { t: number; k: number; sign: string };
export const GAUSS: Ring = { t: 0, k: 1, sign: "i" };

export const mod = (a: number, m: number) => ((a % m) + m) % m;
export const isPrime = (n: number) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
export const primesTo = (n: number) => Array.from({ length: Math.max(0, n - 1) }, (_, i) => i + 2).filter(isPrime);
export const power = (c: number, e: number, m: number) => {
  let out = 1 % m;
  for (let i = 0; i < e; i++) out = mod(out * c, m);
  return out;
};

export const times = ({ t, k }: Ring, [a, b]: Num, [c, d]: Num): Num => [a * c - k * b * d, a * d + b * c + t * b * d];
export const mirror = ({ t }: Ring, [x, y]: Num): Num => [x + t * y, -y];
export const norm = ({ t, k }: Ring, [x, y]: Num) => x * x + t * x * y + k * y * y;
/** How high θ lies above the real axis. */
export const height = ({ t, k }: Ring) => Math.sqrt(k - (t * t) / 4);

/** The number nearest to the point u + vθ, where u and v need not be whole, and the square of the distance. */
export function nearest(r: Ring, [u, v]: Num): { q: Num; d2: number } {
  let best: { q: Num; d2: number } | undefined;
  for (const y of [Math.floor(v), Math.floor(v) + 1]) {
    const x0 = Math.floor(u + (r.t * (v - y)) / 2);
    for (const x of [x0, x0 + 1]) {
      const d2 = norm(r, [u - x, v - y]);
      if (!best || d2 < best.d2 - 1e-9) best = { q: [x, y], d2 };
    }
  }
  return best!;
}
/** a = q · b + rest, with q nearest to the exact quotient. */
export function divide(r: Ring, a: Num, b: Num): { q: Num; rest: Num } {
  const [x, y] = times(r, a, mirror(r, b));
  const { q } = nearest(r, [x / norm(r, b), y / norm(r, b)]);
  const [m, n] = times(r, q, b);
  return { q, rest: [a[0] - m, a[1] - n] };
}
/** Euclid's algorithm: the lines of the calculation. It stops where a remainder is no longer smaller, which happens only if the ring has holes. */
export function euclid(r: Ring, a: Num, b: Num) {
  const lines: { a: Num; b: Num; q: Num; rest: Num }[] = [];
  while (norm(r, b)) {
    const { q, rest } = divide(r, a, b);
    lines.push({ a, b, q, rest });
    if (norm(r, rest) >= norm(r, b)) return { lines, last: null };
    [a, b] = [b, rest];
  }
  return { lines, last: a };
}
/** The smallest a with 0 ≤ a < p such that p divides the norm of a + θ, or null. */
export const rootFor = (r: Ring, p: number) => {
  for (let a = 0; a < p; a++) if (norm(r, [a, 1]) % p === 0) return a;
  return null;
};
/** All numbers of the ring with this norm. */
export function withNorm(r: Ring, n: number) {
  const out: Num[] = [];
  const h = Math.floor(Math.sqrt(n) / height(r) + 1e-9);
  for (let y = -h; y <= h; y++) {
    const [m, w] = [(-r.t * y) / 2, Math.sqrt(n) + 1];
    for (let x = Math.ceil(m - w); x <= m + w; x++) if (norm(r, [x, y]) === n) out.push([x, y]);
  }
  return out;
}

/** 3 − 2i, −i, 7, … */
export function say({ sign }: Ring, [x, y]: Num) {
  const minus = (v: number) => (v < 0 ? `−${-v}` : `${v}`);
  if (!y) return minus(x);
  const s = Math.abs(y) === 1 ? sign : `${Math.abs(y)}${sign}`;
  return x ? `${minus(x)} ${y < 0 ? "−" : "+"} ${s}` : `${y < 0 ? "−" : ""}${s}`;
}
/** The same in brackets, if it has two terms. */
export const inside = (r: Ring, z: Num) => (z[0] && z[1] ? `(${say(r, z)})` : say(r, z));
