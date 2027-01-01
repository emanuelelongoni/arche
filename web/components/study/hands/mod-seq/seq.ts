// Arrows on clocks, short sequences and a network with nine junctions, for the readings on sequences.
import { gcd, mod, upTo } from "../ring-quotient/integers.ts";

/** For each hour: does it arrive under the first arrow, and does it die under the second? */
export function passes(n: number, a: number, b: number) {
  const came = new Set(upTo(n).map((x) => mod(a * x, n)));
  return upTo(n).map((x) => ({ arrives: came.has(x), dies: mod(b * x, n) === 0 }));
}

/** The hours of the clock with mn hours that a section can put over 1: over 1 modulo n, and killed by n. */
export const over1 = (m: number, n: number) => upTo(m * n).filter((b) => mod(b - 1, n) === 0 && mod(n * b, m * n) === 0);

/** How many pairs modulo n the map (x, y) ↦ (ax + by, cy) sends to (x, y), for all pairs, at the place y·n + x. */
export function hits(n: number, a: number, b: number, c: number) {
  const h = upTo(n * n).map(() => 0);
  for (const x of upTo(n)) for (const y of upTo(n)) h[mod(c * y, n) * n + mod(a * x + b * y, n)]++;
  return h;
}

/** A fraction in words, with the denominator above 0. */
export function ratio(p: number, q: number) {
  const g = gcd(p, q) || 1;
  const [a, b] = [(Math.sign(q) * p) / g, Math.abs(q) / g];
  return `${a < 0 ? "−" : ""}${Math.abs(a)}${b === 1 ? "" : `/${b}`}`;
}

export type Wire = [number, number];
/** The window: three rows of three junctions, 0 to 8. The six wires to the right come first, then the six downwards. */
export const WIRES: Wire[] = [...upTo(9).filter((i) => i % 3 < 2).map((i): Wire => [i, i + 1]), ...upTo(6).map((i): Wire => [i, i + 3])];

/** For each junction the least junction of its piece, if only the given wires are there. */
export function pieces(wires: Wire[], size = 9) {
  const home = upTo(size);
  for (const [v, w] of wires) {
    const [a, b] = [home[v], home[w]];
    if (a !== b) home.forEach((h, i) => (home[i] = h === Math.max(a, b) ? Math.min(a, b) : h));
  }
  return home;
}
/** How many currents one can choose freely in the wires. */
export const loops = (wires: Wire[], size = 9) => wires.length - size + new Set(pieces(wires, size)).size;

/** The currents in the twelve wires if the given ones are chosen and nothing piles up. null where the choice does not decide. */
export function decide(chosen: (number | null)[]) {
  const now = [...chosen];
  for (let again = true; again; ) {
    again = false;
    for (const v of upTo(9)) {
      const here = WIRES.flatMap((w, i) => (w.includes(v) ? [i] : []));
      const open = here.filter((i) => now[i] === null);
      if (open.length !== 1) continue;
      const into = here.reduce((s, i) => s + (now[i] ?? 0) * (WIRES[i][1] === v ? 1 : -1), 0);
      now[open[0]] = (WIRES[open[0]][1] === v ? -into : into) || 0;
      again = true;
    }
  }
  return now;
}
/** What piles up at a junction. */
export const piled = (now: number[], v: number) => WIRES.reduce((s, w, i) => s + (w[1] === v ? now[i] : w[0] === v ? -now[i] : 0), 0);
/** The currents of four whirls round the panes, all to the right about. */
export function whirls(k: number[]) {
  const now = WIRES.map(() => 0);
  k.forEach((s, p) => {
    const v = p + (p > 1 ? 1 : 0);
    const add = (a: number, b: number, d: number) => (now[WIRES.findIndex((w) => w[0] === a && w[1] === b)] += d);
    add(v, v + 1, s);
    add(v + 1, v + 4, s);
    add(v + 3, v + 4, -s);
    add(v, v + 3, -s);
  });
  return now.map((x) => x || 0);
}
