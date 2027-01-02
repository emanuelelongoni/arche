// Exact calculation with the numbers w + x√2 + y√3 + z√6, written as [w, x, y, z].

export type Four = [number, number, number, number];
export const ONE: Four = [1, 0, 0, 0];
export const ROOTS = ["", "√2", "√3", "√6"];
export const zero = (a: number[]) => a.every((n) => !n);
export const same = (a: number[], b: number[]) => a.every((n, i) => n === b[i]);
export const value = (a: number[]) => a[0] + a[1] * Math.SQRT2 + a[2] * Math.sqrt(3) + a[3] * Math.sqrt(6);

export const times = ([w, x, y, z]: Four, [p, q, r, s]: Four): Four => [
  w * p + 2 * x * q + 3 * y * r + 6 * z * s,
  w * q + x * p + 3 * y * s + 3 * z * r,
  w * r + y * p + 2 * x * s + 2 * z * q,
  w * s + z * p + x * r + y * q,
];
/** The images of a under the four embeddings: the signs that √2 and √3 get. */
export const SIGNS: [1 | -1, 1 | -1][] = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
export const image = ([w, x, y, z]: Four, [s, t]: number[]): Four => [w, s * x, t * y, s * t * z].map((n) => n + 0) as Four;
/** The different images of a, with the embeddings that lead to each. */
export function images(a: Four) {
  const out: { at: Four; by: number[] }[] = [];
  SIGNS.forEach((s, i) => {
    const b = image(a, s);
    const old = out.find((o) => same(o.at, b));
    if (old) old.by.push(i);
    else out.push({ at: b, by: [i] });
  });
  return out;
}
export const degree = (a: Four) => images(a).length;

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** 1/a as four whole numbers over one positive whole number. Only for a other than 0. */
export function inverse(a: Four): { top: Four; under: number } {
  const q = SIGNS.slice(1).reduce((p, s) => times(p, image(a, s)), ONE);
  const n = times(a, q)[0];
  const g = [...q, n].reduce(gcd) * Math.sign(n);
  return { top: q.map((k) => k / g + 0) as Four, under: n / g };
}
/** The coefficients of the minimal polynomial of a, the constant one first. */
export function minimal(a: Four): number[] {
  let f: Four[] = [ONE];
  for (const { at } of images(a)) {
    const next: Four[] = [...f.map(() => [0, 0, 0, 0] as Four), [0, 0, 0, 0]];
    f.forEach((c, i) => {
      next[i + 1] = next[i + 1].map((n, k) => n + c[k]) as Four;
      next[i] = next[i].map((n, k) => n - times(at, c)[k]) as Four;
    });
    f = next;
  }
  return f.map((c) => c[0] + 0);
}

/** A sum of multiples of names, as one writes it: 3 − √2 + 5√3. */
export function sum(a: number[], names: string[]) {
  const parts = a.flatMap((n, i) => (n ? [`${n < 0 ? "−" : "+"} ${Math.abs(n) === 1 && names[i] ? "" : Math.abs(n)}${names[i]}`] : []));
  return parts.length ? parts.join(" ").replace(/^\+ /, "").replace(/^− /, "−") : "0";
}
export const said = (a: number[]) => sum(a, ROOTS);
const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
export const up = (n: number) => String(n).replace(/\d/g, (d) => UP[+d]);
export const power = (x: string, n: number) => (n === 0 ? "" : n === 1 ? x : `${x}${up(n)}`);
/** A polynomial, the highest power first. */
export const poly = (f: number[], x = "X") => sum([...f].reverse(), f.map((_, i) => power(x, f.length - 1 - i)));
