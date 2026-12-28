// Grain sown at the distance s^c from the centre, with s even between 0 and 1, and in an even direction.

/** The part of the grains within the distance r. */
export const within = (r: number, c: number) => r ** (1 / c);
/** How many times as dense as an even field it is, at the distance r. */
export const dense = (r: number, c: number) => r ** (1 / c - 2) / (2 * c);
/** Pairs (s, turn), the same for everybody. */
export const GRAINS = (() => {
  let k = 20261;
  const next = () => (k = (k * 48271) % 2147483647) / 2147483647;
  return Array.from({ length: 700 }, () => [next(), next() * 2 * Math.PI] as const);
})();
