// The bank that pays a hundred per cent a year at chosen dates, and fractions beside e.

/** What becomes of one coin if interest is paid at these times (between 0 and 1) and at the end of the year. */
export const coin = (dates: number[]) => [...dates, 1].reduce(({ at, v }, t) => ({ at: t, v: v * (1 + t - at) }), { at: 0, v: 1 }).v;
export const fact = (n: number): number => (n ? n * fact(n - 1) : 1);
/** q! (1 + 1/1! + ... + 1/q!), a whole number. */
export const whole = (q: number) => Array.from({ length: q + 1 }, (_, k) => fact(q) / fact(k)).reduce((a, b) => a + b, 0);
/** q! times what is missing to e after the term 1/q!. */
export function rest(q: number): number {
  let [sum, term] = [0, 1];
  for (let k = q + 1; k < q + 40; k++) sum += term /= k;
  return sum;
}
