/** The game with switches. A switch, or a state, is a number in binary: bit i stands for lamp i + 1. The forbidden state is lamp 1 alone. */
export const FORBIDDEN = 1;
export const has = (v: number, i: number) => ((v >> i) & 1) === 1;
/** How many lamps two sets have in common. */
export const shared = (v: number, w: number) => {
  let n = 0;
  for (let x = v & w; x; x >>= 1) n += x & 1;
  return n;
};
/** Everything that the switches make possible: each state, with the first set of switches that gives it. */
export function possible(switches: number[]) {
  const ways = new Map([[0, 0]]);
  switches.forEach((v, k) => [...ways].forEach(([state, way]) => ways.has(state ^ v) || ways.set(state ^ v, way | (1 << k))));
  return ways;
}
/** What a further switch would do: nothing new, lose, or neither. */
export function verdict(switches: number[], v: number): "useless" | "loses" | "safe" {
  const ways = possible(switches);
  return ways.has(v) ? "useless" : ways.has(v ^ FORBIDDEN) ? "loses" : "safe";
}
/** All switches for n lamps on which the verdict is this one. */
export const those = (n: number, switches: number[], says: ReturnType<typeof verdict>) => Array.from({ length: 1 << n }, (_, v) => v).filter((v) => verdict(switches, v) === says);
/** The board goes on with safe switches until there is none. `choose` picks one of a list. */
export function finish(n: number, switches: number[], choose: (from: number[]) => number = (from) => from[0]) {
  const all = [...switches];
  for (let safe = those(n, all, "safe"); safe.length; safe = those(n, all, "safe")) all.push(choose(safe));
  return all;
}
/** Which switches change an odd number of the marked lamps. */
export const odd = (switches: number[], marked: number) => switches.flatMap((v, k) => (shared(v, marked) % 2 ? [k] : []));
