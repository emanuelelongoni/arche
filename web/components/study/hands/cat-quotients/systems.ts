// A system that goes along a path of t places into a circle of c places; c = 0 is the endless one, 0, 1, 2, …
export interface System {
  t: number;
  c: number;
}
/** The place after k steps. */
export const after = ({ t, c }: System, k: number) => (k < t || !c ? k : t + ((k - t) % c));
/** The arrow must send the place after k steps to the place after k steps. The first two numbers of steps that forbid it, or null. */
export function clash(X: System, Y: System): [number, number] | null {
  if (!X.c) return null;
  // The two ways to come to the first place of the circle say all: the rest follows by going on.
  const [i, j] = [X.t, X.t + X.c];
  return after(Y, i) === after(Y, j) ? null : [i, j];
}
