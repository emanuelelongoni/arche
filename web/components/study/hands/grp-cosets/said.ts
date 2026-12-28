import type { Group } from "./groups.ts";

// Small pieces of sentences.
export const and = (o: (string | number)[]) => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
export const often = (n: number) => (n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);
/** An exponent in small raised digits. */
export const sup = (n: number) => [...String(n)].map((c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[+c])).join("");
/** The names of some elements, the last ones left out if there are many. */
export const list = (g: Group, s: number[], most = 8) => (s.length <= most ? s.map((x) => g.names[x]).join(", ") : `${s.slice(0, most - 1).map((x) => g.names[x]).join(", ")}, …`);
/** Elements of a group beside each other, as a product or a sum. */
export const beside = (g: Group, ...x: number[]) => {
  const n = x.map((i) => g.names[i]);
  if (g.sum) return n.join(" + ");
  return n.reduce((a, b) => (a.endsWith(")") && b.startsWith("(") ? a + b : `${a} · ${b}`));
};
/** The name without its spaces, for a narrow place. */
export const tight = (g: Group, x: number) => g.names[x].replaceAll("\u00a0", "");
