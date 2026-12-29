/** Small finite fields. An element is the number with the digits c0, c1, … in base p, for c0 + c1·a + …, and a is a root of the monic polynomial whose lower coefficients are `mod`. */
export type Field = { p: number; n: number; mod: number[] };

export const FIELDS: Record<number, Field> = {
  7: { p: 7, n: 1, mod: [0] },
  8: { p: 2, n: 3, mod: [1, 1, 0] },
  9: { p: 3, n: 2, mod: [1, 0] },
  16: { p: 2, n: 4, mod: [1, 1, 0, 0] },
  25: { p: 5, n: 2, mod: [3, 0] },
  32: { p: 2, n: 5, mod: [1, 0, 1, 0, 0] },
  64: { p: 2, n: 6, mod: [1, 1, 0, 0, 0, 0] },
};

export const size = ({ p, n }: Field) => p ** n;
const digits = ({ p, n }: Field, x: number) => Array.from({ length: n }, (_, i) => Math.floor(x / p ** i) % p);
const whole = ({ p }: Field, d: number[]) => d.reduce((s, c, i) => s + (((c % p) + p) % p) * p ** i, 0);

export const add = (f: Field, x: number, y: number) => {
  const b = digits(f, y);
  return whole(f, digits(f, x).map((c, i) => c + b[i]));
};

export const mul = (f: Field, x: number, y: number) => {
  const [a, b] = [digits(f, x), digits(f, y)];
  const out: number[] = Array(2 * f.n - 1).fill(0);
  a.forEach((c, i) => b.forEach((d, j) => (out[i + j] += c * d)));
  for (let k = out.length - 1; k >= f.n; k--) f.mod.forEach((m, i) => (out[k - f.n + i] -= out[k] * m));
  return whole(f, out.slice(0, f.n));
};

export const power = (f: Field, x: number, m: number) => {
  let r = 1;
  for (let i = 0; i < m; i++) r = mul(f, r, x);
  return r;
};

/** The powers 1, a, a², … of an element until they come back to 1. */
export const powers = (f: Field, x: number) => {
  const out = [1];
  for (let y = x; y !== 1; y = mul(f, y, x)) out.push(y);
  return out;
};

export const solutions = (f: Field, m: number) => Array.from({ length: size(f) }, (_, x) => x).filter((x) => power(f, x, m) === x);

/** Two members of a set whose sum is not in it, the smallest ones, or nothing if the set is closed under sums. */
export const gap = (f: Field, set: number[]): [number, number] | null => {
  const has = new Set(set);
  for (const x of set) for (const y of set) if (y >= x && !has.has(add(f, x, y))) return [x, y];
  return null;
};

/** The orbits of x ↦ x^p, each beginning with its smallest member. */
export const orbits = (f: Field) => {
  const seen = new Set<number>();
  const out: number[][] = [];
  for (let x = 0; x < size(f); x++) {
    if (seen.has(x)) continue;
    const o = [x];
    for (let y = power(f, x, f.p); y !== x; y = power(f, y, f.p)) o.push(y);
    o.forEach((y) => seen.add(y));
    out.push(o);
  }
  return out;
};

/** The product of X − y over an orbit: its coefficients from the constant one upwards. */
export const polynomial = (f: Field, orbit: number[]) =>
  orbit.reduce<number[]>(
    (c, y) => {
      const minus = mul(f, whole(f, [-1]), y);
      return Array.from({ length: c.length + 1 }, (_, i) => add(f, i ? c[i - 1] : 0, i < c.length ? mul(f, minus, c[i]) : 0));
    },
    [1],
  );

const UP = ["⁰", "¹", "²", "³", "⁴", "⁵", "⁶"];
/** A sum of powers as one writes it, the highest power first. */
export const written = (c: number[], letter: string) =>
  c
    .map((k, i) => (k === 0 ? "" : i === 0 ? `${k}` : `${k === 1 ? "" : k}${letter}${i === 1 ? "" : UP[i]}`))
    .filter(Boolean)
    .reverse()
    .join(" + ") || "0";
export const name = (f: Field, x: number, letter = "a") => written(digits(f, x), letter);

export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
