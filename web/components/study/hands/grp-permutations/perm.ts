// Permutations of 0, …, n − 1 as the lists of their values. In a product the one on the right acts first.

export type Perm = number[];
export const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const after = (s: Perm, t: Perm): Perm => t.map((x) => s[x]);
export const inverse = (s: Perm): Perm => upTo(s.length).map((y) => s.indexOf(y));
export const same = (s: Perm, t: Perm) => s.every((x, i) => x === t[i]);
/** s, told with the names that r gives: r s r⁻¹. */
export const renamed = (r: Perm, s: Perm): Perm => after(after(r, s), inverse(r));
/** s with the values of a and b exchanged: the product s (a b). */
export const exchanged = (s: Perm, a: number, b: number): Perm => s.map((x, i) => (i === a ? s[b] : i === b ? s[a] : x));
export const power = (s: Perm, m: number): Perm => {
  let p = upTo(s.length);
  for (let i = 0; i < m; i++) p = after(s, p);
  return p;
};
/** All cycles, points that stay among them, each from its smallest point on, in the order of these points. */
export function cycles(s: Perm): number[][] {
  const seen = new Set<number>();
  return s.flatMap((_, i) => {
    if (seen.has(i)) return [];
    const c = [];
    for (let x = i; !seen.has(x); x = s[x]) {
      seen.add(x);
      c.push(x);
    }
    return [c];
  });
}
export const shape = (s: Perm) => cycles(s).map((c) => c.length).sort((a, b) => b - a);
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
export const order = (s: Perm) => shape(s).reduce((a, b) => (a * b) / gcd(a, b), 1);
/** The pairs of places whose values stand in the wrong order. */
export const inversions = (s: Perm) => s.flatMap((x, i) => s.slice(i + 1).flatMap((y, j) => (x > y ? [[i, i + 1 + j]] : [])));
/** In brackets, without the points that stay. */
export const written = (s: Perm, first = 0) =>
  cycles(s)
    .filter((c) => c.length > 1)
    .map((c) => `(${c.map((x) => x + first).join("\u00a0")})`)
    .join("") || "e";
export const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));
/** The perfect shuffle of an even number of cards: where the card from each place goes. */
export const shuffle = (n: number): Perm => upTo(n).map((i) => (i < n / 2 ? 2 * i : 2 * i - (n - 1)));

/** All that can be reached from the start by the moves. */
export function reached<T>(start: T, moves: ((x: T) => T)[], key: (x: T) => string): T[] {
  const [seen, all] = [new Set([key(start)]), [start]];
  for (let i = 0; i < all.length; i++)
    for (const m of moves) {
      const y = m(all[i]);
      if (!seen.has(key(y))) {
        seen.add(key(y));
        all.push(y);
      }
    }
  return all;
}

/** The pieces of a drawing with these points and lines, each in the order of its points. */
export function pieces(n: number, lines: number[][]): number[][] {
  const of = upTo(n);
  for (const [a, b] of lines) {
    const [x, y] = [of[a], of[b]];
    of.forEach((z, i) => z === y && (of[i] = x));
  }
  return [...new Set(of)].map((x) => upTo(n).filter((i) => of[i] === x));
}

/** The next permutation in a row of games that chance decides: every arrangement is equally likely. */
export function mixed(n: number, chance: () => number): Perm {
  const p = upTo(n);
  for (let i = n - 1; i > 0; i--) {
    const j = Math.floor(chance() * (i + 1));
    [p[i], p[j]] = [p[j], p[i]];
  }
  return p;
}

export interface Ring { points: number[]; x: number; y: number; r: number }
/** Circles for the cycles, side by side in a field, with `gap` from each point to the next, or less if there is no room. */
export function laid(cs: number[][], W: number, H: number, gap: number, pad: number): { rings: Ring[]; k: number } {
  const all = cs.map((points, i) => ({ points, i })).sort((a, b) => b.points.length - a.points.length || a.i - b.i);
  for (let k = 1; ; k *= 0.94) {
    const size = (c: number[]) => (c.length > 1 ? (gap * k) / (2 * Math.sin(Math.PI / c.length)) : 0) + pad * k;
    const rows: { c: number[]; s: number }[][] = [];
    // The largest stands alone at the left if the others do not fit beside each other.
    const total = all.reduce((t, { points }) => t + 2 * size(points), 0);
    const big = total > W ? all[0] : null;
    const left = big ? 2 * size(big.points) : 0;
    let used = Infinity;
    for (const x of big ? all.slice(1) : all) {
      const s = size(x.points);
      if (used + 2 * s > W - left + 0.01) {
        rows.push([]);
        used = 0;
      }
      rows.at(-1)!.push({ c: x.points, s });
      used += 2 * s;
    }
    const high = rows.reduce((t, r) => t + 2 * r[0].s, 0);
    if ((high > H || left > Math.min(W, H) || rows.some((r) => 2 * r[0].s > W - left)) && k > 0.05) continue;
    const rings: Ring[] = big ? [{ points: big.points, x: left / 2, y: H / 2, r: left / 2 - pad * k }] : [];
    let y = (H - high) / 2;
    for (const r of rows) {
      let x = left + (W - left - r.reduce((t, q) => t + 2 * q.s, 0)) / 2;
      for (const { c, s } of r) {
        rings.push({ points: c, x: x + s, y: y + r[0].s, r: s - pad * k });
        x += 2 * s;
      }
      y += 2 * r[0].s;
    }
    return { rings, k };
  }
}
/** Where the point number i of a ring stands: the first at the top, and on with the clock. */
export const on = (g: Ring, i: number, r = g.r): [number, number] => {
  const t = (2 * Math.PI * i) / g.points.length - Math.PI / 2;
  return [round(g.x + r * Math.cos(t)), round(g.y + r * Math.sin(t))];
};
export const round = (x: number) => Math.round(x * 100) / 100;
