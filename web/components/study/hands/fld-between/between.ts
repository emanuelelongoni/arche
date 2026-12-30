/** The mathematics behind the tools of the readings on groups and fields. */

export type Q = [number, number];
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** A fraction in lowest terms, with a positive denominator. The denominator 0 stands for infinity. */
export const q = (n: number, d: number): Q => {
  const g = gcd(n, d) || 1;
  const s = d < 0 || (d === 0 && n < 0) ? -1 : 1;
  return [(s * n) / g, (s * d) / g];
};
export const plus = ([a, b]: Q, [c, d]: Q) => q(a * d + b * c, b * d);
export const times = ([a, b]: Q, [c, d]: Q) => q(a * c, b * d);
export const value = ([a, b]: Q) => a / b;

/** x, 1 − x, 1/x, 1/(1 − x), (x − 1)/x, x/(x − 1). */
export const six = ([n, d]: Q): Q[] => [q(n, d), q(d - n, d), q(d, n), q(d, d - n), q(n - d, n), q(n, n - d)];
export const j = (x: number) => (x * x - x + 1) ** 3 / (x * x * (x - 1) ** 2);

/** The symmetry ρ^a κ^b of the square c, ic, −c, −ic: κ first, then a quarter turns. */
export type Sym = [number, number];
export const SYMMETRIES: Sym[] = [[0, 0], [1, 0], [2, 0], [3, 0], [0, 1], [1, 1], [2, 1], [3, 1]];
export const after = ([a, b]: Sym, [c, d]: Sym): Sym => [(a + (b ? 4 - c : c)) % 4, (b + d) % 2];
export const undo = ([a, b]: Sym): Sym => (b ? [a, b] : [(4 - a) % 4, 0]);
export const no = ([a, b]: Sym) => 4 * b + a;

/** A number Σ (u + vi) c^k with k = 0, …, 3, where c is the fourth root of 2. */
export type Num = [number, number][];
export const move = ([a, b]: Sym, z: Num): Num =>
  z.map(([u, v], k) => {
    let w: [number, number] = [u, b ? -v : v];
    for (let t = 0; t < (a * k) % 4; t++) w = [-w[1], w[0]];
    return [w[0] + 0, w[1] + 0];
  });
export const same = (y: Num, z: Num) => y.every(([u, v], k) => u === z[k][0] && v === z[k][1]);
export const point = (z: Num) => z.reduce(([x, y], [u, v], k) => [x + u * 2 ** (k / 4), y + v * 2 ** (k / 4)], [0, 0]);

/** The different numbers among the images of z under the eight symmetries, z itself first. */
export const orbit = (z: Num) => SYMMETRIES.map((s) => move(s, z)).filter((y, k, all) => all.findIndex((w) => same(w, y)) === k);
/** Points sorted into bunches: two points nearer than d are in the same bunch. */
export function bunches(points: number[][], d: number) {
  const out: number[][][] = [];
  for (const p of points) {
    const near = out.filter((b) => b.some((r) => Math.hypot(p[0] - r[0], p[1] - r[1]) < d));
    for (const b of near) out.splice(out.indexOf(b), 1);
    out.push([...near.flat(), p]);
  }
  return out;
}

/** For marks that overlap: how many there are, and a place for this number a little further out than their middle. The middle of the picture is (c, c). */
export const crowds = (points: number[][], c: number) =>
  bunches(points, 11).filter((b) => b.length > 1).map((b) => {
    const [x, y] = [0, 1].map((i) => b.reduce((s, p) => s + p[i], 0) / b.length);
    const r = Math.hypot(x - c, y - c);
    const [u, v] = r > 1 ? [(x - c) / r, (y - c) / r] : [0.7, -0.7];
    const out = 14 + Math.max(...b.map((p) => (p[0] - x) * u + (p[1] - y) * v));
    return { n: b.length, x: x + out * u, y: y + out * v + 4.5 };
  });

/** The ten fields with their groups, in the numbering of SYMMETRIES, and their places in the diagram. */
export const FIELDS: { name: string; group: number[]; x: number; y: number }[] = [
  { name: "L", group: [0], x: 180, y: 22 },
  { name: "c", group: [0, 4], x: 36, y: 88 },
  { name: "ic", group: [0, 6], x: 104, y: 88 },
  { name: "√2, i", group: [0, 2], x: 180, y: 88 },
  { name: "(1+i)c", group: [0, 5], x: 256, y: 88 },
  { name: "(1−i)c", group: [0, 7], x: 324, y: 88 },
  { name: "√2", group: [0, 2, 4, 6], x: 80, y: 154 },
  { name: "i", group: [0, 1, 2, 3], x: 180, y: 154 },
  { name: "i√2", group: [0, 2, 5, 7], x: 280, y: 154 },
  { name: "ℚ", group: [0, 1, 2, 3, 4, 5, 6, 7], x: 180, y: 218 },
];
const inside = (a: number[], b: number[]) => a.every((x) => b.includes(x));
export const fieldOf = (group: number[]) => FIELDS.findIndex((f) => f.group.length === group.length && inside(f.group, group));
/** The lines of the diagram: no other field stands between the two. */
export const LINES = FIELDS.flatMap((f, i) =>
  FIELDS.flatMap((g, k) => (f.group.length < g.group.length && inside(f.group, g.group) && !FIELDS.some((h) => h.group.length > f.group.length && h.group.length < g.group.length && inside(f.group, h.group) && inside(h.group, g.group)) ? [[i, k]] : [])),
);
/** The field to which a symmetry carries a field: its group is conjugated. */
export const carried = (s: Sym, f: number) => fieldOf(FIELDS[f].group.map((h) => no(after(after(s, SYMMETRIES[h]), undo(s)))).sort((a, b) => a - b));

/** The different sets k·S modulo a prime p, S itself first. */
export function images(p: number, s: number[]) {
  const seen = new Map<string, number[]>();
  for (let k = 1; k < p; k++) {
    const t = s.map((a) => (k * a) % p).sort((a, b) => a - b);
    if (!seen.has(t.join())) seen.set(t.join(), t);
  }
  return [...seen.values()];
}
export const sum = (p: number, s: number[]) => s.reduce(([x, y], a) => [x + Math.cos((2 * Math.PI * a) / p), y + Math.sin((2 * Math.PI * a) / p)], [0, 0]);

/** x ↦ (ax + b)/(cx + d). */
export type Map4 = [number, number, number, number];
export const SUBSTITUTIONS: { name: string; m: Map4; fixed?: string }[] = [
  { name: "x + 1", m: [1, 1, 0, 1] },
  { name: "1 − x", m: [-1, 1, 0, 1], fixed: "x(1 − x)" },
  { name: "1/x", m: [0, 1, 1, 0], fixed: "x + 1/x" },
  { name: "1/(1 − x)", m: [0, 1, -1, 1], fixed: "(x³ − 3x + 1)/(x² − x)" },
  { name: "(1 + x)/(1 − x)", m: [1, 1, -1, 1], fixed: "(x⁴ − 6x² + 1)/(x³ − x)" },
  { name: "2x", m: [2, 0, 0, 1] },
];
export const apply = ([a, b, c, d]: Map4, [n, e]: Q) => q(a * n + b * e, c * n + d * e);
/** The order of a substitution, 0 if it is infinite. Over ℚ a finite order is at most 6. */
export function order(m: Map4) {
  let p = m;
  for (let n = 1; n <= 6; n++) {
    if (p[1] === 0 && p[2] === 0 && p[0] === p[3]) return n;
    const [a, b, c, d] = p;
    p = [a * m[0] + b * m[2], a * m[1] + b * m[3], c * m[0] + d * m[2], c * m[1] + d * m[3]];
  }
  return 0;
}
