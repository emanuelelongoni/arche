// Right sides that whole numbers reach, and the same matrix with remainders in place of whole numbers.
import { area, det, send, type Map2, type P2 } from "./areas.ts";

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const mod = (n: number, p: number) => ((n % p) + p) % p;
/** Whole x and y with x·a + y·b = c, or null. */
export function reach(a: P2, b: P2, c: P2): P2 | null {
  const D = area(a, b);
  const [p, q] = [area(c, b), area(a, c)];
  if (D) return p % D || q % D ? null : [p / D || 0, q / D || 0];
  if (p || q) return null;
  const i = a[0] || b[0] ? 0 : 1;
  const g = gcd(a[i], b[i]);
  if (!g) return c[0] || c[1] ? null : [0, 0];
  // With D = 0, a and b are whole multiples of one shortest whole vector, and c is one too. Compare the multipliers.
  if (c[i] % g) return null;
  for (let r = 0; r <= 40; r++) for (let x = -r; x <= r; x++) for (const y of [r - Math.abs(x), Math.abs(x) - r]) if (x * a[0] + y * b[0] === c[0] && x * a[1] + y * b[1] === c[1]) return [x || 0, y || 0];
  return null;
}
/** The matrix with remainders by n: which columns it sends to zero, and which columns are images. */
export function clock(m: Map2, n: number) {
  const zero = new Set<string>();
  const image = new Set<string>();
  for (let x = 0; x < n; x++)
    for (let y = 0; y < n; y++) {
      const to = send(m, [x, y]).map((k) => mod(k, n));
      image.add(to.join());
      if (!to[0] && !to[1]) zero.add([x, y].join());
    }
  const d = mod(det(m), n);
  const all = Array.from({ length: n }, (_, k) => k);
  return { zero, image, d, inverse: all.find((k) => mod(k * d, n) === 1), kills: all.find((r) => r && mod(r * d, n) === 0) };
}
/** The column of the proof: r times (-b, a) for a row (a, b) that r does not make zero, or (r, 0). */
export function column({ a, b, c, d }: Map2, r: number, n: number): P2 {
  const row = [[a, b], [c, d]].find((x) => x.some((k) => mod(r * k, n)));
  return row ? [mod(-r * row[1], n), mod(r * row[0], n)] : [r, 0];
}
