// Tables of numbers one after another, and tables of composition for one object with three arrows.

export type Table = number[][];
/** The table that does the work of first `a`, then `b`. */
export const then = (b: Table, a: Table): Table => b.map((row) => a[0].map((_, j) => row.reduce((s, v, i) => s + v * a[i][j], 0)));

/** The four open places of the table of the arrows 1, a, b (0, 1, 2): a∘a, a∘b, b∘a, b∘b. In g∘f the arrow f is done first. */
export type Open = [number, number, number, number];
export const after = (t: Open, g: number, f: number) => (!g ? f : !f ? g : t[(g - 1) * 2 + (f - 1)]);
/** The first h, g, f for which the brackets matter. */
export function trouble(t: Open): [number, number, number] | null {
  for (const h of [1, 2]) for (const g of [1, 2]) for (const f of [1, 2]) if (after(t, after(t, h, g), f) !== after(t, h, after(t, g, f))) return [h, g, f];
  return null;
}
/** An arrow that undoes x on both sides, or -1. */
export const undoes = (t: Open, x: number) => [0, 1, 2].findIndex((y) => !after(t, x, y) && !after(t, y, x));
export const ALL: Open[] = Array.from({ length: 81 }, (_, k) => [Math.floor(k / 27), Math.floor(k / 9) % 3, Math.floor(k / 3) % 3, k % 3]);
export const LAWFUL = ALL.filter((t) => !trouble(t)).length;
