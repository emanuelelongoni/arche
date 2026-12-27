// Pairs in one number, along the diagonals; BigInt, since the codes of codes grow fast.
export const pack = (m: bigint, n: bigint) => ((m + n) * (m + n + 1n)) / 2n + m;
const root = (n: bigint) => {
  if (n < 2n) return n;
  let x = n;
  for (let y = (x + 1n) / 2n; y < x; y = (x + n / x) / 2n) x = y;
  return x;
};
export function unpack(c: bigint): [bigint, bigint] {
  const d = (root(8n * c + 1n) - 1n) / 2n;
  const m = c - (d * (d + 1n)) / 2n;
  return [m, d - m];
}
/** The first two in one number, this and the third in one, and so on. */
export const hide = (a: bigint[]) => a.slice(1).reduce(pack, a[0]);
export function find(c: bigint, k: number): bigint[] {
  if (k === 1) return [c];
  const [rest, last] = unpack(c);
  return [...find(rest, k - 1), last];
}
export const LETTERS = " abcdefghijklmnopqrstuvwxyz";
/** The numbers as letters, with a dot for a number that stands for none. */
export const spelled = (a: bigint[]) => a.map((n) => (n < 27n ? LETTERS[Number(n)] : "·")).join("");
export const numbers = (word: string) => [...word].map((l) => BigInt(LETTERS.indexOf(l)));
