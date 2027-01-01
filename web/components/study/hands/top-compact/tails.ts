/** The edges of a box in the space of sequences: 1/2ⁿ, 1/n or 1/√n. */
export type Edges = "halves" | "one over n" | "one over root n";
export const edge = (e: Edges, n: number) => (e === "halves" ? 2 ** -n : e === "one over n" ? 1 / n : 1 / Math.sqrt(n));
/** The length of (0, …, 0, a_{N+1}, a_{N+2}, …), or infinity. */
export const rest = (e: Edges, N: number) => {
  if (e === "halves") return 2 ** -N / Math.sqrt(3);
  if (e === "one over root n") return Infinity;
  let s = (Math.PI * Math.PI) / 6;
  for (let n = 1; n <= N; n++) s -= 1 / (n * n);
  return Math.sqrt(s);
};
/** The length of (a_1, …, a_N, 0, 0, …). */
export const start = (e: Edges, N: number) => {
  let s = 0;
  for (let n = 1; n <= N; n++) s += edge(e, n) ** 2;
  return Math.sqrt(s);
};
/** The fewest coordinates after which the rest is shorter than half of ε, or −1. */
export const enough = (e: Edges, eps: number) => {
  if (e === "one over root n") return -1;
  let N = 0;
  while (rest(e, N) >= eps / 2) N++;
  return N;
};
