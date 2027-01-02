/** A club begins with 1. After n comes 2n or 2n + 1. `steps` says which, 0 or 1. */
export const club = (steps: number[]) => steps.reduce((all, s) => [...all, 2 * all[all.length - 1] + s], [1]);
/** The members of both. Once they have parted they never meet again. */
export const common = (a: number[], b: number[]) => a.filter((n) => b.includes(n));
/** The steps that lead from 1 to n. */
export const steps = (n: number) => [...n.toString(2)].slice(1).map(Number);
