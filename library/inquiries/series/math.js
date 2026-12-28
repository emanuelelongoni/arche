// The mathematics of the pieces, without a page.

/** Purses: the coin number n (from 1 on), the total of all coins after the number n, and the total. */
const basel = Math.PI ** 2 / 6;
export const purses = {
  halves: { coin: (n) => 0.5 ** n, after: (n) => 0.5 ** n, all: 1 },
  thirds: { coin: (n) => 3 ** -n, after: (n) => 3 ** -n / 2, all: 0.5 },
  squares: { coin: (n) => 1 / (n * n), after: (n) => basel - sum(n, (k) => 1 / (k * k)), all: basel },
  harmonic: { coin: (n) => 1 / n, after: () => Infinity, all: Infinity },
  mixed: { coin: (n) => (n % 2 ? 3 : 2) * 4 ** -Math.ceil(n / 2), after: (n) => (5 / 3) * 4 ** -Math.floor(n / 2) - (n % 2 ? 3 * 4 ** -Math.ceil(n / 2) : 0), all: 5 / 3 },
};
export function sum(n, f) {
  let s = 0;
  for (let k = 1; k <= n; k++) s += f(k);
  return s;
}
/** Pay x: go through the coins and take each one that still fits. The numbers of the coins taken, and what is left. */
export const pay = (coin, x, most) => {
  const taken = [];
  let rest = x;
  for (let n = 1; n <= most; n++) if (coin(n) <= rest + 1e-13) {
    taken.push(n);
    rest = Math.max(0, rest - coin(n));
  }
  return { taken, rest };
};
/** The stretches in which an amount can lie when it has been decided about the first n coins, joined where they touch. */
export const stretches = ({ coin, after }, n) => {
  let at = [0];
  for (let k = 1; k <= n; k++) at = at.flatMap((s) => [s, s + coin(k)]);
  at.sort((a, b) => a - b);
  const out = [];
  for (const s of at) {
    const last = out.at(-1), e = s + after(n);
    if (last && s <= last[1] + 1e-12) last[1] = Math.max(last[1], e);
    else out.push([s, e]);
  }
  return out;
};
/** How many of 1, 1/2, 1/3, … one needs for more than M. The last two are calculated from the logarithm. */
export const patience = { 2: "4", 3: "11", 5: "83", 10: "12\\,367", 20: "272\\,400\\,600", 100: "1.5 \\cdot 10^{43}" };

export const random = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
/** One row of throws: the sums ±a(1) ± … ± a(n), read off at the places given. */
export const throws = (a, places, rnd) => {
  const out = [];
  let s = 0, n = 0;
  for (const p of places) {
    while (n < p) s += (rnd() < 0.5 ? -1 : 1) * a(++n);
    out.push(s);
  }
  return out;
};
/** p times taken, q times given back, of 1 − 1/2 + 1/3 − …: the first partial sums, and the value. */
export const mixed = (p, q, most) => {
  const out = [];
  let s = 0, up = 1, down = 2;
  while (out.length < most) {
    for (let i = 0; i < p && out.length < most; i++, up += 2) out.push((s += 1 / up));
    for (let i = 0; i < q && out.length < most; i++, down += 2) out.push((s -= 1 / down));
  }
  return out;
};
export const value = (p, q) => Math.log(2) + Math.log(p / q) / 2;

/** Ten arrows of the length 1 in equal angles, so with the sum zero, in a bad order: first all those on one side. */
const angles = Array.from({ length: 10 }, (_, i) => 10 + 36 * i);
export const arrows = angles.map((a) => [Math.cos((a * Math.PI) / 180), Math.sin((a * Math.PI) / 180)]);
export const walk = (order) => {
  let x = 0, y = 0;
  return order.map((i) => [(x += arrows[i][0]), (y += arrows[i][1])]);
};
export const far = (order) => Math.max(0, ...walk(order).map(([x, y]) => Math.hypot(x, y)));
