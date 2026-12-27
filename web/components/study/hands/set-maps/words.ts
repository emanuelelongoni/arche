// Sets and lists as they stand in a sentence.
export const listed = (o: (string | number)[]) => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
export const braces = (o: (string | number)[]) => (o.length ? `{${o.join(", ")}}` : "∅");
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** The points of `all` that are pressed, after one more press. */
export const toggled = (set: number[], x: number) => (set.includes(x) ? set.filter((y) => y !== x) : [...set, x].sort((a, b) => a - b));
