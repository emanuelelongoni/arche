// How near a number is to 1 for a prime p, and what p-th powers do to it.

/** The exponent of p in the number x, which is not 0. */
export function exponent(x: bigint, p: number) {
  let k = 0;
  for (; x % BigInt(p) === 0n; x /= BigInt(p)) k++;
  return k;
}
/** The last digits of x, written with powers of p, the last one at the end. */
export function digits(x: bigint, p: number, places: number) {
  const out: number[] = [];
  for (let i = 0; i < places; i++, x /= BigInt(p)) out.unshift(Number(x % BigInt(p)));
  return out;
}
/** x, x^p, x^(p²), …: each with the largest j for which p^j divides it minus 1, or null for the number 1 itself. */
export function powers(x: number, p: number, rows: number) {
  let y = BigInt(x);
  return Array.from({ length: rows }, (_, k) => {
    if (k) y **= BigInt(p);
    return { y, k, j: y === 1n ? null : exponent(y - 1n, p) };
  });
}
