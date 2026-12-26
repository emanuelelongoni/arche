/** The model behind the bench with the three bottles. The counting is chemistry, the amounts and temperatures are invented. */

/** The pair that a bottle holds: neighbours, one place between, opposite. */
export type Pair = "neighbours" | "between" | "opposite";
export const PAIRS: Pair[] = ["neighbours", "between", "opposite"];
/** The products with a third equal change, by the steps round the ring, and how many places lead to each. */
export const WAYS: Record<Pair, number[]> = { neighbours: [2, 2, 0], between: [1, 2, 1], opposite: [0, 4, 0] };
export const STEPS = ["1, 1, 4", "1, 2, 3", "2, 2, 2"];
export const PORTIONS = 14;
export const TESTS = [
  { name: "roughly", cost: 1, least: 0.1 },
  { name: "carefully", cost: 3, least: 0.03 },
  { name: "very carefully", cost: 6, least: 0.01 },
];

export interface Case {
  /** What the bottles A, B, C hold. */
  holds: Pair[];
  /** The share of each product in what comes out of each bottle. */
  shares: number[][];
  /** Where the three pure products melt. */
  melts: number[];
  /** What the thermometer shows too much, always. */
  zero: number;
}
export interface Sample {
  product: number;
  shown: number;
}

export function random(seed: number) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const gauss = (r: () => number) => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
const shuffled = <T,>(list: T[], r: () => number) =>
  list.map((x) => [r(), x] as const).sort((a, b) => a[0] - b[0]).map((x) => x[1]);

export function fill(seed: number): Case {
  const r = random(seed);
  const holds = shuffled(PAIRS, r);
  const shares = holds.map((p) => {
    const raw = WAYS[p].map((n) => n * Math.exp(1.5 * gauss(r)));
    const whole = raw.reduce((a, b) => a + b);
    return raw.map((x) => x / whole);
  });
  const low = 45 + 25 * r();
  const next = low + 1 + 9 * r();
  const melts = shuffled([low, next, next + 1 + 9 * r()], r);
  return { holds, shares, melts, zero: 1.5 * gauss(r) };
}

/** What one separation of a bottle brings to light, in the order of the melting points shown. */
export function separate(c: Case, bottle: number, test: number, seed: number): Sample[] {
  const r = random(seed);
  return c.shares[bottle]
    .map((share, product) => {
      const impure = Math.min(3, 0.04 / Math.max(share, 1e-9));
      return { product, share, shown: Math.round((c.melts[product] + c.zero - impure + 0.3 * gauss(r)) * 10) / 10 };
    })
    .filter((s) => s.share >= TESTS[test].least)
    .map(({ product, shown }) => ({ product, shown }))
    .sort((a, b) => a.shown - b.shown);
}

const orders = <T,>(list: T[]): T[][] =>
  list.length < 2 ? [list] : list.flatMap((x, i) => orders([...list.slice(0, i), ...list.slice(i + 1)]).map((o) => [x, ...o]));

/**
 * Every way to name the bottles that explains all that was found. Nothing is concluded from what is missing. The
 * products carry no names yet: one only knows which samples are the same substance.
 */
export function left(found: Set<number>[]): Pair[][] {
  return orders(PAIRS).filter((names) =>
    orders([0, 1, 2]).some((is) => names.every((p, i) => [...found[i]].every((product) => WAYS[p][is[product]] > 0))),
  );
}
