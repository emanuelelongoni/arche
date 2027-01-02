/** The cubic X³ - aX² + bX - 2 and the one whose roots are the fourth powers of its roots. */
export function fourthPowers(a: number, b: number) {
  const [a1, b1] = [a * a - 2 * b, b * b - 4 * a]; // the squares: X³ - a1 X² + b1 X - 4
  return { sum: a1 * a1 - 2 * b1, pairs: b1 * b1 - 8 * a1 }; // X³ - sum X² + pairs X - 16
}
/** The six places, with the field that belongs to each. For the first one there is none. */
export const PLACES = [
  { a: 0, b: 0, gamma: 0, p: 0 },
  { a: -2, b: 0, gamma: -32, p: 11 },
  { a: 2, b: 4, gamma: -96, p: 19 },
  { a: -4, b: 4, gamma: -960, p: 43 },
  { a: -2, b: 8, gamma: -5280, p: 67 },
  { a: -4, b: 28, gamma: -640320, p: 163 },
] as const;
