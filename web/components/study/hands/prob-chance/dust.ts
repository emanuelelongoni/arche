/** The pieces of the stick from 0 to 1 that hold the points whose first m pairs of binary digits are all allowed. Pieces that touch are one. */
export function dust(allowed: boolean[], m: number): [number, number][] {
  let pieces: [number, number][] = [[0, 1]];
  for (let k = 0; k < m; k++) {
    const next: [number, number][] = [];
    for (const [a, b] of pieces) {
      allowed.forEach((ok, i) => {
        if (ok) next.push([a + ((b - a) * i) / 4, a + ((b - a) * (i + 1)) / 4]);
      });
    }
    pieces = next;
  }
  const out: [number, number][] = [];
  for (const [a, b] of pieces) {
    const last = out[out.length - 1];
    if (last && last[1] === a) last[1] = b;
    else out.push([a, b]);
  }
  return out;
}
