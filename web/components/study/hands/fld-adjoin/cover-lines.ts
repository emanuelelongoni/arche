/* The lines through 0 in the plane over the remainders modulo a prime p. */
export type Line = number; // 0, …, p − 1 for the line of (1, m), and p for the line of (0, 1)

export const on = (p: number, l: Line, x: number, y: number) => (l === p ? x === 0 : (y - l * x) % p === 0);
/** The points on none of the lines. The point 0 is among them only if there is no line. */
export const missed = (p: number, lines: Line[]) => {
  const out: [number, number][] = [];
  for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if (!lines.some((l) => on(p, l, x, y))) out.push([x, y]);
  return out;
};
export const lineOf = (p: number, x: number, y: number): Line => {
  if (!x) return p;
  for (let m = 0; m < p; m++) if ((y - m * x) % p === 0) return m;
  return 0;
};
