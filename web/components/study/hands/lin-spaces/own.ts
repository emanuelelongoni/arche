import { kept } from "../kit";

/** The two numbers with which the reader's own list begins. */
export const list = kept({ x: 2, y: 1 });
/** The reader's own pond, and the list with which it is compared. */
export const pond = kept({ start: 103, caught: 100, first: 100 });
/** The direction in which the reader looks at the cube. */
export const sight = kept<{ w: [number, number, number] }>({ w: [1, 1, 1] });
