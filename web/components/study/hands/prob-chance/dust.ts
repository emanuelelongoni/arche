type Piece = [number, number];
/** Pieces that touch are one. */
function join(pieces: Piece[]) {
  const out: Piece[] = [];
  for (const [a, b] of pieces) {
    const last = out[out.length - 1];
    if (last && last[1] === a) last[1] = b;
    else out.push([a, b]);
  }
  return out;
}

/** The pieces of the stick from 0 to 1 that hold the points whose first m pairs of binary digits are all allowed. */
export function dust(allowed: boolean[], m: number): Piece[] {
  let pieces: Piece[] = [[0, 1]];
  for (let k = 0; k < m; k++) {
    pieces = pieces.flatMap(([a, b]) => allowed.flatMap((ok, i): Piece[] => (ok ? [[a + ((b - a) * i) / 4, a + ((b - a) * (i + 1)) / 4]] : [])));
  }
  return join(pieces);
}

/** The same for blocks of the lengths 2, 3, 4, ..., of which none may show only ones. */
export function blocks(m: number): Piece[] {
  let pieces: Piece[] = [[0, 1]];
  for (let k = 2; k < m + 2; k++) {
    const n = 2 ** k;
    pieces = pieces.flatMap(([a, b]) => Array.from({ length: n - 1 }, (_, i): Piece => [a + ((b - a) * i) / n, a + ((b - a) * (i + 1)) / n]));
  }
  return join(pieces);
}
/** The chance that none of the first m blocks shows only ones. */
export const weight = (m: number) => Array.from({ length: m }, (_, i) => 1 - 2 ** -(i + 2)).reduce((a, x) => a * x, 1);
