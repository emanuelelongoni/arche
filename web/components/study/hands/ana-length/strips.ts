// A set of strips in a stick that is cut into eight, and the same set moved to the right by some halves of a strip.

export const STRIPS = 8;
/** The common parts of the set and its copy, as [from, to] in halves of a strip. */
export function common(set: readonly number[], shift: number): [number, number][] {
  const out: [number, number][] = [];
  for (let h = 0; h < 2 * STRIPS; h++) {
    const back = h - shift;
    if (set.includes(h >> 1) && back >= 0 && set.includes(back >> 1)) {
      const last = out.at(-1);
      if (last && last[1] === h) last[1] = h + 1;
      else out.push([h, h + 1]);
    }
  }
  return out;
}
/** Both together are longer than the stick and the shift, so they must meet. */
export const crowded = (set: readonly number[], shift: number) => 4 * set.length > 2 * STRIPS + shift;
