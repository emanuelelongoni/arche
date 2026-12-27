// Eight points, the remainders modulo 7 and ∞, and the maps z ↦ (az + b)/(cz + d) on them.
export const INFINITY = 7;
export const mod7 = (x: number) => ((x % 7) + 7) % 7;
export const inverse7 = (x: number) => [0, 1, 4, 5, 2, 3, 6][mod7(x)];
export const determinant = ([a, b, c, d]: number[]) => mod7(a * d - b * c);
/** Where each of the eight points goes; the determinant must not be 0. */
export const fraction = ([a, b, c, d]: number[]) =>
  Array.from({ length: 8 }, (_, z) => {
    const [top, below] = z === INFINITY ? [mod7(a), mod7(c)] : [mod7(a * z + b), mod7(c * z + d)];
    return below ? mod7(top * inverse7(below)) : INFINITY;
  });
/** The remainders other than 0 that are squares. */
export const SQUARES = [1, 2, 4];
