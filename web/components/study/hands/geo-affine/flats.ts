import { div, lowest, q, type Pt, type Q } from "./exact.ts";

/** Two ships, the first at P with the velocity v, the second at Q with w. When they are at one place, or, if never, how their tracks lie. */
export function voyages(p: Pt, v: Pt, r: Pt, w: Pt): { does: "together" } | { does: "abreast" } | { does: "meet"; time: Q } | { does: "skew"; tracks: "parallel" } | { does: "skew"; tracks: "cross"; at: [Q, Q]; first: Q; second: Q } {
  const d: Pt = [r[0] - p[0], r[1] - p[1]];
  const u: Pt = [v[0] - w[0], v[1] - w[1]];
  if (!u[0] && !u[1]) return !d[0] && !d[1] ? { does: "together" } : { does: "abreast" };
  if (d[0] * u[1] === d[1] * u[0]) return { does: "meet", time: u[0] ? q(d[0], u[0]) : q(d[1], u[1]) };
  const det = v[0] * w[1] - v[1] * w[0];
  if (!det) return { does: "skew", tracks: "parallel" };
  // p + a v = r + b w
  const [first, second] = [q(d[0] * w[1] - d[1] * w[0], det), q(d[0] * v[1] - d[1] * v[0], det)];
  return { does: "skew", tracks: "cross", at: [0, 1].map((i) => q(BigInt(p[i]) * first.d + BigInt(v[i]) * first.n, first.d)) as [Q, Q], first, second };
}

/** All that two flats of the dimensions d and e can do in a space of the dimension n: how many directions they share, and how large their join is if they meet and if they do not. */
export function together(n: number, d: number, e: number) {
  const rows = [];
  for (let k = Math.max(0, d + e - n); k <= Math.min(d, e); k++) rows.push({ k, meet: d + e - k, miss: d + e - k + 1 <= n ? d + e - k + 1 : null });
  return rows;
}

/** The four evenings of the nine players. */
export const EVENINGS = [
  { name: "Monday", tables: ["ABC", "DEF", "GHI"] },
  { name: "Tuesday", tables: ["ADG", "BEH", "CFI"] },
  { name: "Wednesday", tables: ["AEI", "BFG", "CDH"] },
  { name: "Thursday", tables: ["AFH", "BDI", "CEG"] },
];
export const PLAYERS = [..."ABCDEFGHI"];
/** The evening on which two different players meet, and the table of a player on an evening. */
export const meets = (a: string, b: string) => EVENINGS.find((e) => e.tables.some((t) => t.includes(a) && t.includes(b)))!;
export const table = (evening: (typeof EVENINGS)[number], a: string) => evening.tables.find((t) => t.includes(a))!;
/** Where the player r goes in the shift that takes a to b, b ≠ a: by one parallelogram, or by two if r is at the table of a and b. */
export function goes(a: string, b: string, r: string): { to: string; by: { from: string; to: string; via: string; side: string; along: string; start: string }[] } {
  const along = meets(a, b);
  if (r === a) return { to: b, by: [] };
  const step = (from: string, to: string, via: string) => {
    const side = table(meets(from, via), to);
    const row = table(along, via);
    return { from, to: [...side].find((x) => row.includes(x))!, via, side, along: row, start: to };
  };
  if (!table(along, a).includes(r)) {
    const s = step(a, b, r);
    return { to: s.to, by: [s] };
  }
  const help = PLAYERS.find((x) => !table(along, a).includes(x))!;
  const one = step(a, b, help);
  const two = step(help, one.to, r);
  return { to: two.to, by: [one, two] };
}

/** A line on the ground, ax + by = c, in lowest terms: c, a, b. */
export const line = (a: number, b: number, c: number) => lowest([q(a), q(b), q(c)]);
export const quotient = (a: number, b: number) => div(q(a), q(b));
