// Two steps, one after the other: maps of the places 1, …, n into themselves, written as the lists of their values from 0.

export type Step = number[];
/** First `first`, then `then`. */
export const after = (then: Step, first: Step): Step => first.map((v) => then[v]);
export const undoable = (f: Step) => new Set(f).size === f.length;
export const back = (f: Step): Step => f.map((_, y) => f.indexOf(y));
/** Two places that go to the same place, and that place. */
export function merged(f: Step): [number, number, number] | null {
  for (let j = 0; j < f.length; j++) {
    const i = f.indexOf(f[j]);
    if (i < j) return [i, j, f[j]];
  }
  return null;
}
/** The first place at which two maps differ, or -1. */
export const differ = (f: Step, g: Step) => f.findIndex((v, i) => v !== g[i]);
