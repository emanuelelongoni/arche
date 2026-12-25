// A lamp that is on when a stretch of time begins, and is switched whenever half of what is left of it is over.
export interface Lamp {
  on: boolean;
  /** How often it has been switched since it was switched on. */
  presses: number;
  /** Until the next press, in the unit of time that was given. */
  next: number;
}
export function lampAt(whole: number, left: number): Lamp {
  const presses = Math.floor(Math.log2(whole / left) + 1e-12);
  return { on: presses % 2 === 0, presses, next: left - whole / 2 ** (presses + 1) };
}
