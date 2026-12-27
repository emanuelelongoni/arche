import { EVENINGS } from "../geo-affine/flats.ts";
import { gcd } from "../nt-division/whole.ts";

/** A point [h : x : y], or the line ax + by = ch as [−c : a : b]. */
export type V = [number, number, number];
/** Without a common divisor, the first number that is not 0 positive. */
export function low(v: V): V {
  const g = gcd(gcd(v[0], v[1]), v[2]) || 1;
  const s = (v.find((x) => x) ?? 1) < 0 ? -1 : 1;
  return v.map((x) => (x ? (s * x) / g : 0)) as V;
}
/** The common point of two different lines, or the line through two different points; 0 0 0 if they are the same. */
export const cross = (a: V, b: V): V => low([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]);
export const none = (v: V) => v.every((x) => !x);
/** Two lines ax + by = ch: what they have in common. */
export function common(one: [number, number, number], two: [number, number, number]): { kind: "no line" } | { kind: "same" } | { kind: "ground" | "infinity"; at: V } {
  const [l, m] = [one, two].map(([a, b, c]): V => [-c, a, b]);
  if (none(l) || none(m)) return { kind: "no line" };
  const at = cross(l, m);
  return none(at) ? { kind: "same" } : { kind: at[0] ? "ground" : "infinity", at };
}

/** The thirteen tables: the twelve of the evenings, each with the host of its evening, and the one of the hosts. */
export const HOSTS = ["J", "K", "L", "M"];
export const TABLES = [...EVENINGS.flatMap((e, i) => e.tables.map((t) => t + HOSTS[i])), HOSTS.join("")];
/** What is left if the four people of one table go home: the other twelve tables without them, by the person whom they have lost. */
export const without = (gone: string) => [...gone].map((host) => ({ host, tables: TABLES.filter((t) => t !== gone && t.includes(host)).map((t) => t.replace(host, "")) }));
