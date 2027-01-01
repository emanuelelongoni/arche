/** Two copies of 0, 1, 2, … and both maps n ↦ n + 1. `uses[x]` says that x uses f and goes to x + 1; otherwise it goes back to x − 1. The number 0 always uses f, and every number that is not shown goes back. */
export const SHOWN = 8;
export const FIRST = Array.from({ length: SHOWN }, (_, x) => x === 0);
export const to = (uses: boolean[], x: number) => (uses[x] ? x + 1 : x - 1);
/** Who comes to y, also from outside the picture. */
export const comers = (uses: boolean[], y: number) => [y - 1, y + 1].filter((x) => x >= 0 && to(uses, x) === y);
export const places = Array.from({ length: SHOWN }, (_, y) => y);
