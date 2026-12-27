/** The ends of a chain of n equal links of the length 1, each turned against the one before by `late` turns and older ones shrunk by the factor q in the meantime. The last link lies along the first axis. */
export function chain(n: number, late: number, q = 1): [number, number][] {
  let [x, y] = [0, 0];
  const ends: [number, number][] = [[0, 0]];
  // Seen from the newest puff: turn and shrink what is there, and add one link.
  for (let k = 0; k < n; k++) {
    const angle = 2 * Math.PI * late * k;
    x += Math.cos(angle) * q ** -k;
    y += Math.sin(angle) * q ** -k;
    ends.push([x, y]);
  }
  const s = q ** (n - 1);
  const back = -2 * Math.PI * late * (n - 1);
  return ends.map(([u, v]) => [s * (u * Math.cos(back) - v * Math.sin(back)), s * (u * Math.sin(back) + v * Math.cos(back))]);
}
export const width = (n: number, late: number, q = 1) => Math.hypot(...chain(n, late, q)[n]);

/** After how many puffs a chain without friction is closed. `hundredths` is how late each puff comes, in hundredths of a turn. It is null if the chain is straight. */
export function closes(hundredths: number) {
  const h = Math.abs(Math.round(hundredths)) % 100;
  if (h === 0) return null;
  let [a, b] = [100, h];
  while (b) [a, b] = [b, a % b];
  return 100 / a;
}

/** What friction leaves of the push cos ωt: r = ω/ω₀, c in units of ω₀. The width in units of the push that never changes, and the delay as a part of a turn. */
export function answer(r: number, c: number) {
  const [re, im] = [1 - r * r, 2 * c * r];
  return { wide: 1 / Math.hypot(re, im), late: Math.atan2(im, re) / (2 * Math.PI) };
}
/** Where the width is largest, or null if it only gets smaller. */
export const peak = (c: number) => (2 * c * c < 1 ? Math.sqrt(1 - 2 * c * c) : null);
