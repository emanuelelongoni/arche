/** A sequence of coin tosses written in turns: how many results there are, and how many of them are heads. */
export interface Turn {
  who: "you" | "I";
  heads: number;
  tails: number;
}
/** After a positive number of results, half of them heads: the results of one kind that bring the share to 99 or 1 in a hundred. This is exact as long as all the numbers in it are safe integers, and approximate beyond. */
export function answer(heads: number, all: number, up: boolean): Turn {
  const tails = all - heads;
  return up ? { who: "I", heads: Math.max(1, 99 * tails - heads), tails: 0 } : { who: "I", heads: 0, tails: Math.max(1, 99 * heads - tails) };
}
/** The fewest results of one kind that bring the share back to one half. */
export function balance(heads: number, all: number): Turn {
  const tails = all - heads;
  return { who: "you", heads: Math.max(0, tails - heads), tails: Math.max(0, heads - tails) };
}
export const sums = (turns: Turn[]) => turns.reduce(([h, n], t) => [h + t.heads, n + t.heads + t.tails], [0, 0]);

/** The share of heads along the way, at places on a scale on which equal steps multiply. */
export function way(turns: Turn[], points = 40) {
  const out: [number, number][] = [];
  let [h, n] = [0, 0];
  for (const t of turns) {
    const m = t.heads + t.tails;
    for (let i = n ? 0 : 1; i <= points && m; i++) {
      const k = n ? n * ((n + m) / n) ** (i / points) - n : m ** (i / points);
      // Within one turn heads and tails are mixed evenly. Where they alternate this is the share after each pair, drawn as one line.
      out.push([n + k, (h + (t.heads * k) / m) / (n + k)]);
    }
    h += t.heads;
    n += m;
  }
  return out;
}

/** The fractions from 0 to 1, by the size of the denominator: 0, 1, 1/2, 1/3, 2/3, … */
export function fractions(count: number) {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  const out: [number, number][] = [
    [0, 1],
    [1, 1],
  ];
  for (let q = 2; out.length < count; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) out.push([p, q]);
  return out.slice(0, count);
}
/** The first umbrella over x at stage m, counted from 1, or 0 if there is none. The kth is 2^-(k+m) wide, for k = 1, 2, … */
export function over(x: number, m: number, list: [number, number][]) {
  return list.findIndex(([p, q], i) => Math.abs(x - p / q) < 2 ** -(i + 1 + m) / 2) + 1;
}
