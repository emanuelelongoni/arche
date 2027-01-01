// Sequences of integers and their remainders. BigInt, since the numbers grow like factorials.

const sums = (term: (n: number, f: bigint) => bigint, count: number) => {
  const out: bigint[] = [];
  let [f, s] = [1n, 0n];
  for (let n = 1; n <= count; n++) {
    f *= BigInt(n);
    s += term(n, f);
    out.push(s);
  }
  return out;
};
/** `limit` is the integer to which the sequence converges in the sense of k-closeness for all k, or null. */
export const SEQUENCES = [
  { name: "1! + … + n!", limit: null, settles: true, all: (c: number) => sums((_, f) => f, c) },
  { name: "1·1! + … + n·n!", limit: -1, settles: true, all: (c: number) => sums((n, f) => BigInt(n) * f, c) },
  { name: "1, 2, 3, …", limit: null, settles: false, all: (c: number) => sums(() => 1n, c) },
  { name: "2, 4, 8, …", limit: null, settles: false, all: (c: number) => Array.from({ length: c }, (_, i) => 2n ** BigInt(i + 1)) },
];
export const remainder = (a: bigint, k: number) => Number(((a % BigInt(k)) + BigInt(k)) % BigInt(k));
/** From which place on (counted from 1) all remainders are equal, or null. The third and the fourth sequence repeat, so that a long piece decides. */
export function stays(which: number, k: number): number | null {
  const all = SEQUENCES[which].all(3 * k + 12).map((a) => remainder(a, k));
  let n = all.length;
  while (n > 1 && all[n - 2] === all[all.length - 1]) n--;
  return all.length - n > k ? n : null;
}
