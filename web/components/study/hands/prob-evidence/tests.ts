/** The five readings of the device, in per cent. */
export const READINGS = [
  { name: "a", price: 1, worth: 10 },
  { name: "b", price: 4, worth: 20 },
  { name: "c", price: 5, worth: 20 },
  { name: "d", price: 20, worth: 30 },
  { name: "e", price: 70, worth: 20 },
];
/** A test is a set of readings, written in bits. */
export const BASKETS = Array.from({ length: 32 }, (_, b) => b);
export const has = (b: number, i: number) => ((b >> i) & 1) === 1;
const sum = (b: number, k: "price" | "worth") => READINGS.reduce((s, r, i) => (has(b, i) ? s + r[k] : s), 0);
export const price = (b: number) => sum(b, "price");
export const worth = (b: number) => sum(b, "worth");

/** The basket that is worth most among those that cost at most as much, the cheapest of them if there are several. */
export const better = (b: number) => BASKETS.filter((c) => price(c) <= price(b)).reduce((x, c) => (worth(c) > worth(x) || (worth(c) === worth(x) && price(c) < price(x)) ? c : x));

/** Whether it takes the steepest pieces first, without leaving one out. */
export const steepest = (b: number) => [0, 1, 3, 7, 15, 31].includes(b);

const LOG = [0];
const logFactorial = (n: number) => {
  for (let i = LOG.length; i <= n; i++) LOG.push(LOG[i - 1] + Math.log(i));
  return LOG[n];
};
export const binomial = (n: number, k: number, p: number) => (p <= 0 ? +(k === 0) : p >= 1 ? +(k === n) : Math.exp(logFactorial(n) - logFactorial(k) - logFactorial(n - k) + k * Math.log(p) + (n - k) * Math.log(1 - p)));

/** A fair coin: the chance of a number of heads at least as far from one half of the tosses. */
export function pValue(n: number, heads: number) {
  const far = Math.abs(2 * heads - n);
  let p = 0;
  for (let k = 0; k <= n; k++) if (Math.abs(2 * k - n) >= far) p += binomial(n, k, 0.5);
  return Math.min(1, p);
}

/** The logarithm of the fortune of somebody who bets on a rival against the fair coin. */
export const logFortune = (n: number, heads: number, rival: number) => heads * Math.log(2 * rival) + (n - heads) * Math.log(2 * (1 - rival));
