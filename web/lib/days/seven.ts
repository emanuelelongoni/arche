/** Seven lamps in three circles: 0 to 3 hold the message, 4 to 6 are set so that every circle has an even number of lit lamps (Hamming's code of length 7). */
export const CIRCLES = [
  [0, 1, 2, 4],
  [0, 1, 3, 5],
  [0, 2, 3, 6],
];
export const withChecks = (message: number[]) => [...message.slice(0, 4), ...CIRCLES.map(([a, b, c]) => (message[a] + message[b] + message[c]) % 2)];
/** Which circles have an odd number of lit lamps. */
export const odd = (lamps: number[]) => CIRCLES.map((c) => c.reduce((sum, i) => sum + lamps[i], 0) % 2 === 1);
/** The one lamp that lies in exactly the odd circles, or null if none is odd. */
export const culprit = (lamps: number[]) => {
  const wrong = odd(lamps);
  return wrong.some(Boolean) ? lamps.findIndex((_, i) => CIRCLES.every((c, k) => c.includes(i) === wrong[k])) : null;
};
