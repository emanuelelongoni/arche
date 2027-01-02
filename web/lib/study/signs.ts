import { numberOf } from "../drill.ts";

// Whether a wrong answer shows a mistake that comes back. Which answers do is written in library/mistakes.

/** Wrong options, any of which is a sign; the options marked, and no others; or the number given in some of the rows. */
export type Sign = { any: number[] } | { exactly: number[] } | { rows: Record<string, number> };
export interface Signs {
  /** The id of the mistake. */
  of: string;
  sign: Sign;
}

/** A sign as the file gives it. Yes is 0 and no is 1, as in the key of a drill. */
export const signOf = (raw: unknown): Sign => {
  if (typeof raw === "boolean") return { any: [raw ? 0 : 1] };
  if (Array.isArray(raw)) return { any: raw as number[] };
  const o = raw as { exactly?: number[] };
  return o.exactly ? { exactly: o.exactly } : { rows: raw as Record<string, number> };
};

const strength = (sign: Sign, given: number[]) => {
  if ("any" in sign) return sign.any.filter((i) => given.includes(i)).length;
  if ("exactly" in sign) return sign.exactly.length === given.length && sign.exactly.every((i) => given.includes(i)) ? 1 : 0;
  return Object.entries(sign.rows).filter(([row, n]) => given[Number(row)] === n).length;
};

/** The mistake that a wrong answer shows, or null. Numbers may come as they were typed. Where it fits several, the one with the most signs, and of equals the first. */
export function shows(signs: Signs[] | undefined, given: unknown): string | null {
  const list = typeof given === "number" ? [given] : Array.isArray(given) ? given.map((g) => (typeof g === "string" ? numberOf(g) : (g as number))) : [];
  let best: string | null = null;
  let most = 0;
  for (const { of, sign } of signs ?? []) {
    const n = strength(sign, list);
    if (n > most) [best, most] = [of, n];
  }
  return best;
}

/** The page on which a drill stands. */
export const pageOf = (drill: string) => drill.slice(0, drill.lastIndexOf("/"));

/**
 * The questions about a mistake, in the order in which to ask them: first those not answered yet, and not from the page
 * where the mistake was made, since they come there anyway. `from` is the drill that showed it, which is not asked again.
 * With `after` a question uses an idea of its own page. It is left out unless the reader has been there, or is on one of
 * the pages named, which stand on it.
 */
export function inTurn<T extends { id: string; after?: string[] }>(ask: T[], from: string, answered: Set<string>): T[] {
  const page = pageOf(from);
  const been = new Set([...answered].map(pageOf)).add(page);
  const wait = (q: T) => (answered.has(q.id) ? 2 : 0) + (pageOf(q.id) === page ? 1 : 0);
  return ask.filter((q) => q.id !== from && (!q.after || been.has(pageOf(q.id)) || q.after.includes(page))).sort((a, b) => wait(a) - wait(b));
}

/** Where to go back to from a page: the first reading it stands on, or that page itself, or the first of all. */
export const leadOf = <T extends { id: string; under: string[] }>(earlier: T[], page: string): T =>
  earlier.find((r) => r.under.includes(page)) ?? earlier.find((r) => r.id === page) ?? earlier[0];
