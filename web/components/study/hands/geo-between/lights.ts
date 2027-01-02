/** The shares of red, green and blue in a light, in tenths: three numbers with the sum 10. */
export type Light = readonly [number, number, number];
export type Part = { light: Light; n: number };
export const NAMES = ["A", "B", "C"] as const;
export const LAMPS: Light[] = [[6, 2, 2], [2, 6, 2], [2, 2, 6]];
/** So many parts of the light to match stand on the left. */
export const PARTS = 4;

/** What several lights give together: the amounts of red, green and blue, and their sum. */
export function together(parts: Part[]) {
  const sum = [0, 1, 2].map((i) => parts.reduce((s, p) => s + p.n * p.light[i], 0));
  return { sum, of: sum[0] + sum[1] + sum[2] };
}
export type Mixed = ReturnType<typeof together>;
/** The shares in tenths, or null if nothing shines. */
export const shares = (m: Mixed): Light | null => (m.of ? [(10 * m.sum[0]) / m.of, (10 * m.sum[1]) / m.of, (10 * m.sum[2]) / m.of] : null);
/** Whether two lights have the same shares, calculated without fractions. A dark half is like no other. */
export const alike = (l: Mixed, r: Mixed) => l.of > 0 && r.of > 0 && l.sum.every((x, i) => x * r.of === r.sum[i] * l.of);

/** The amounts of A, B and C, perhaps negative, that are together 4 D. */
export const needed = (d: Light): [number, number, number] => [d[0] - 2, d[1] - 2, d[2] - 2];

/** Which lamps stand beside D, which face it, and which are off, when the two halves are alike. */
export function placed(d: Light) {
  const n = needed(d);
  const which = (f: (x: number) => boolean) => [0, 1, 2].filter((i) => f(n[i]));
  return { n, left: which((x) => x < 0), right: which((x) => x > 0), off: which((x) => x === 0) };
}
/** All ways to place the three lamps: what stands on the left, beside D. The last one leaves the right side empty. */
export const WAYS = [[], [0], [1], [2], [1, 2], [0, 2], [0, 1], [0, 1, 2]];

const light = (v: number) => Math.round(255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - 0.055));
/** The colour on the screen: the shares, as amounts of its three lamps. */
export const colour = (s: Light) => `rgb(${s.map((x) => light(x / 10)).join(" ")})`;

/* ── A meter ──────────────────────────────────────────────────────────────────────────────── */

export const FOUR: { name: string; light: Light }[] = [
  { name: "A", light: LAMPS[0] },
  { name: "B", light: LAMPS[1] },
  { name: "C", light: LAMPS[2] },
  { name: "E", light: [0, 7, 3] },
];
export const T: Light = [1, 4, 5];
export const read = (m: Light, p: Light) => m[0] * p[0] + m[1] * p[1] + m[2] * p[2];
/** What the meter says about T and the four lamps. */
export function verdict(m: Light) {
  const lamps = FOUR.map((l) => read(m, l.light));
  const t = read(m, T);
  const [lo, hi] = [Math.min(...lamps), Math.max(...lamps)];
  const same = FOUR.filter((_, i) => lamps[i] === t).map((l) => l.name);
  const kind = lo === hi ? "blind" : t > hi || t < lo ? "beyond" : t === hi || t === lo ? "edge" : "between";
  return { lamps, t, lo, hi, same, kind } as const;
}

/* ── The map ──────────────────────────────────────────────────────────────────────────────── */

export const SIDE = 42;
const H = Math.sqrt(3) / 2;
export const [LEFT, TOP] = [30, 24];
/** Where a light stands on the map: red at the left corner, green at the top, blue at the right. */
export const at = (p: Light): [number, number] => [LEFT + SIDE * (p[1] / 2 + p[2]), Number((TOP + SIDE * H * (10 - p[1])).toFixed(2))];
/** The light with whole tenths that is nearest to a place of the map. */
export function nearestLight(x: number, y: number): Light {
  let best: Light = [10, 0, 0];
  let d = Infinity;
  for (const l of ALL) {
    const [u, v] = at(l);
    const e = (u - x) ** 2 + (v - y) ** 2;
    if (e < d) [best, d] = [l, e];
  }
  return best;
}
export const ALL: Light[] = Array.from({ length: 11 }, (_, g) => Array.from({ length: 11 - g }, (_, b): Light => [10 - g - b, g, b])).flat();
/** One step to the side trades red for blue, one step up takes green from the larger of the two others. */
export function step([r, g, b]: Light, d: number, upright: boolean): Light {
  const to: Light = !upright ? [r - d, g, b + d] : d > 0 ? (r >= b ? [r - 1, g + 1, b] : [r, g + 1, b - 1]) : r < b ? [r + 1, g - 1, b] : [r, g - 1, b + 1];
  return to.every((x) => x >= 0) ? to : [r, g, b];
}
