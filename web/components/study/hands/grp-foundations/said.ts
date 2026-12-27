// Small pieces of sentences.

export const and = (o: (string | number)[]) => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** An exponent in small raised digits. */
export const sup = (n: number) => [...String(n)].map((c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[+c])).join("");
/** The first members of a long list, and the last one. */
export const short = (o: (string | number)[], most = 9) => (o.length <= most ? o.join(", ") : `${o.slice(0, most - 2).join(", ")}, …, ${o.at(-1)}`);
