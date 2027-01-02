/** The mathematics of the tools for the readings on sums of squares. */

export const mod = (a: number, m: number) => ((a % m) + m) % m;
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));

export type Multiple = { m: number; p: number; x: number[] };
/** The two remainders of x modulo m that lie nearest to 0, the smaller one in size first. */
export const remainders = (x: number, m: number): number[] => {
  const r = mod(x, m);
  return r === 0 ? [0, m] : r <= m - r ? [r, r - m] : [r - m, r];
};
/** One step of the descent: multiply by the sum of the squares of u and divide by m². For two or four numbers. */
export function step({ m, p, x }: Multiple, u: number[]): Multiple {
  const [a, b, c, d] = [...x, 0, 0];
  const [s, t, v, w] = [...u.map((n, i) => (i ? -n : n)), 0, 0];
  const z = [a * s - b * t - c * v - d * w, a * t + b * s + c * w - d * v, a * v - b * w + c * s + d * t, a * w + b * v - c * t + d * s];
  return { m: u.reduce((n, r) => n + r * r, 0) / m, p, x: z.slice(0, x.length).map((n) => Math.abs(n) / m) };
}

export const twoSquares = (n: number) => {
  for (let x = 0; x * x <= n; x++) if (Number.isInteger(Math.sqrt(n - x * x))) return true;
  return false;
};
/** How often the prime q occurs in n. */
export const times = (n: number, q: number) => {
  let k = 0;
  while (n % q === 0) [n, k] = [n / q, k + 1];
  return k;
};
export function factors(n: number): [number, number][] {
  const out: [number, number][] = [];
  for (let q = 2; q * q <= n; q++) {
    const k = times(n, q);
    if (k) (out.push([q, k]), (n /= q ** k));
  }
  return n > 1 ? [...out, [n, 1]] : out;
}

/** A crossing (a, b) with a ≥ b ≥ 0 and a² + b² = s, the one with the largest a. */
export function crossing(s: number): [number, number] | null {
  if (s > 0 && [3, 7, 11, 19, 23].some((q) => times(s, q) % 2)) return null;
  for (let a = Math.floor(Math.sqrt(s)); 2 * a * a >= s; a--) {
    const b = Math.sqrt(s - a * a);
    if (Number.isInteger(b)) return [a, b];
  }
  return null;
}
/** Around a circle with the odd diameter m the square of the diameter can grow to a crossing only by 3, 7, 11, … Where it has grown by t, the circle meets this crossing. */
export const meets = (m: number, t: number) => crossing((m * m + t) / 4);
export function lost(m: number): number {
  for (let t = 3; ; t += 4) if (meets(m, t)) return t;
}
/** The first crossing outside that circle in the column x ≤ m/2: its height, and by how much the square of the diameter has grown there. */
export function climb(m: number, x: number): { y: number; t: number } {
  let y = Math.floor(Math.sqrt(Math.max(0, (m * m) / 4 - x * x)));
  while (4 * (x * x + y * y) < m * m) y++;
  return { y, t: 4 * (x * x + y * y) - m * m };
}

type Z = [number, number];
const times2 = ([a, b]: Z, [c, d]: Z): Z => [a * c - b * d, a * d + b * c];
export type Prime = { p: number; of: Z; often: number };
/** The number with s factors of each prime and the mirror images for the rest, turned by quarter turns. */
export function way(primes: Prime[], s: number[], turn: number): Z {
  let z: Z = [1, 0];
  primes.forEach(({ of, often }, i) => {
    for (let k = 0; k < often; k++) z = times2(z, k < s[i] ? of : [of[0], -of[1]]);
  });
  for (let k = 0; k < turn; k++) z = times2(z, [0, 1]);
  return z.map((v) => v + 0) as Z;
}

/** The crossings with 1 ≤ x² + y² ≤ r². */
export function crossings(r: number): number {
  let n = -1;
  for (let x = -r; x <= r; x++) n += 2 * Math.floor(Math.sqrt(r * r - x * x)) + 1;
  return n;
}
/** N divided by 1, 3, 5, … without the fractions, with signs in turn, up to the divisor d. */
export function alternating(n: number, d: number): number {
  let s = 0;
  for (let e = 1; e <= d; e += 2) s += (e % 4 === 1 ? 1 : -1) * Math.floor(n / e);
  return s;
}

/** The point (x, y)/t with integers x, y and t > 0 without a common factor. */
export type Point = { x: number; y: number; t: number };
const lowest = (x: number, y: number, t: number): Point => {
  const g = gcd(gcd(x, y), t) * Math.sign(t);
  return { x: x / g + 0, y: y / g + 0, t: t / g };
};
/** Where the line through a point of the circle x² + y² = n and the crossing (a, b) meets the circle again. `next` is t times the square of the distance. */
export function along({ x, y, t }: Point, [a, b]: Z, n: number): { to: Point; next: number } {
  const next = t * n - 2 * (a * x + b * y) + t * (a * a + b * b);
  const s = a * a + b * b - n;
  return { to: lowest(a * next + s * (x - t * a), b * next + s * (y - t * b), next), next };
}

export type Solution = [k: number, l: number, x: number, e: number];
/** All solutions of kx + le = u with odd x < 2l and odd e. */
export function solutions(u: number): Solution[] {
  const out: Solution[] = [];
  for (let k = 1; k < u; k++) for (let l = 1; l < u; l++) for (let x = 1; x < 2 * l && k * x < u; x += 2) if ((u - k * x) % l === 0 && ((u - k * x) / l) % 2) out.push([k, l, x, (u - k * x) / l]);
  return out;
}
export const partner = ([k, l, x, e]: Solution): Solution => [l, k, e % (2 * k), x + 2 * l * Math.floor(e / (2 * k))];

/** The distance of a point of a cell to the nearest corner, and to the middle. */
export const reach = (x: number[]) => ({ corner: Math.hypot(...x.map((v) => Math.min(v, 1 - v))), middle: Math.hypot(...x.map((v) => v - 0.5)) });
