/** The calculations behind the tools on Banach spaces, kept apart from the pictures so that they can be tested. */

/** The two baskets of the dealer: apples, pears, what one pays for them and what one gets for them. */
export const BASKETS = [
  { name: "first", apples: 3, pears: 1, buy: 10, sell: 9 },
  { name: "second", apples: 1, pears: 2, buy: 9.5, sell: 8 },
];
/** What one earns with one basket if single fruit has these prices: by unpacking a basket, or by packing one. Not positive if one loses. */
export const trades = (apple: number, pear: number) =>
  BASKETS.map((b) => {
    const fruit = b.apples * apple + b.pears * pear;
    return { ...b, fruit, unpack: fruit - b.buy, pack: b.sell - fruit };
  });
/** The prices of a pear at which nobody earns, for a given price of an apple. Empty if the first number is the larger one. */
export const honest = (apple: number): [number, number] => {
  const ends = BASKETS.map((b) => [(b.sell - b.apples * apple) / b.pears, (b.buy - b.apples * apple) / b.pears]);
  return [Math.max(0, ...ends.map((e) => e[0])), Math.min(...ends.map((e) => e[1]))];
};

/** The cart: mass 1, one second, a force that is constant on each of equally long pieces. */
export const drive = (force: number[]) => {
  const h = 1 / force.length;
  let [x, v] = [0, 0];
  const way = [{ x, v }];
  for (const w of force) {
    x += v * h + (w * h * h) / 2;
    v += w * h;
    way.push({ x, v });
  }
  return way;
};
/** The smallest change, in the sense of squares, after which the cart stands still at one metre: add a line. */
export const arrive = (force: number[]) => {
  const n = force.length;
  const end = drive(force)[n];
  const lever = force.map((_, i) => 1 / 2 - (i + 0.5) / n);
  const long = lever.reduce((s, l) => s + (l * l) / n, 0);
  // The mean of the force must be 0, and its mean against 1/2 - t must be 1.
  const task = 1 - (end.x - end.v / 2);
  return force.map((w, i) => w - end.v + (task / long) * lever[i]);
};

/** The lamps, from the second 0 on; 1 is on. */
export const LAMPS: [string, (n: number, own: number[]) => number][] = [
  ["every other second", (n) => n % 2],
  ["times that double", (n) => Math.floor(Math.log2(n + 1)) % 2],
  ["your own eight, repeated", (n, own) => own[n % own.length]],
];
/** The smallest and the largest average over a window of this length among the first `starts` places. */
export const windows = (lamp: (n: number) => number, length: number, starts: number) => {
  let now = 0;
  for (let n = 0; n < length; n++) now += lamp(n);
  let [low, high] = [now, now];
  for (let m = 1; m < starts; m++) {
    now += lamp(m + length - 1) - lamp(m - 1);
    low = Math.min(low, now);
    high = Math.max(high, now);
  }
  return { low: low / length, high: high / length };
};

/** A good list on which the weights give -1, or nothing if all weights are 0. The place is that of the first weight that is not 0. */
export const against = (weights: number[]) => {
  const k = weights.findIndex((f) => f !== 0);
  if (k < 0) return null;
  const next = weights[k + 1] ?? 0;
  return { k, entry: -(1 + next) / weights[k], next };
};

/** The share of white between a and b on the nth day. The stripes are 1/2^n wide, and the first is black. */
export const white = (n: number, a: number, b: number) => {
  const w = 2 ** -n;
  // The white part of the wall from 0 to t.
  const upTo = (t: number) => {
    const pair = Math.floor(t / (2 * w));
    return pair * w + Math.max(0, t - pair * 2 * w - w);
  };
  return (upTo(b) - upTo(a)) / (b - a);
};
/** The average of the first n walls, on each of 2^n equally wide pieces: the share of ones among the digits. */
export const piled = (n: number) =>
  Array.from({ length: 2 ** n }, (_, i) => {
    let ones = 0;
    for (let k = i; k; k >>= 1) ones += k & 1;
    return ones / n;
  });

/** The entry of the table in this row and column, both counted from 0: a digit of the row's number. */
export const entry = (row: number, column: number) => (row >> column) & 1;
/** Does the row survive the first `steps` steps, if in each column the rows with the chosen entry are kept? */
export const left = (row: number, keep: number[], steps: number) => keep.slice(0, steps).every((c, k) => entry(row, k) === c);
/** The kth member is the first later row that is left after k steps. */
export const diagonal = (keep: number[], steps: number) => {
  const out: number[] = [];
  let row = -1;
  for (let k = 1; k <= steps; k++) {
    do row++;
    while (!left(row, keep, k));
    out.push(row);
  }
  return out;
};

/** Solving 3x = 1 with a machine that answers c times what it is asked: the sums after 0, 1, 2, … questions. */
export const sums = (c: number, n: number) => {
  const out = [0];
  for (let i = 0; i < n; i++) out.push(out[i] + c * (1 - 3 * out[i]));
  return out;
};
