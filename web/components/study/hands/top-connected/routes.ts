export type Hole = { x: number; y: number };
/** The walker goes from P to Q, over a point m of the middle line. */
export const P = { x: 60, y: 160 };
export const Q = { x: 580, y: 160 };
export const MID = 320;

/** The height on the middle line of the one route that meets a hole, or null if no route does. */
export const spoils = ({ x, y }: Hole) => {
  if (x <= P.x || x >= Q.x) return null;
  const part = x <= MID ? (x - P.x) / (MID - P.x) : (Q.x - x) / (Q.x - MID);
  return P.y + (y - P.y) / part;
};

/** The height of the route over m at the place x. */
export const height = (m: number, x: number) => P.y + (m - P.y) * (x <= MID ? (x - P.x) / (MID - P.x) : (Q.x - x) / (Q.x - MID));

/** Holes strewn by a fixed rule, none of them at P or Q. */
export const dust = (n: number): Hole[] => Array.from({ length: n }, (_, i) => ({ x: 30 + ((i * 0.6180339887 + 0.13) % 1) * 580, y: 24 + ((i * 0.7548776662 + 0.37) % 1) * 272 }));
