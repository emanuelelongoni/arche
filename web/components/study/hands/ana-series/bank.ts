// The bank that pays a hundred per cent a year at chosen dates, and fractions beside e.

/** What becomes of one coin if interest is paid at these times (between 0 and 1) and at the end of the year. */
export const coin = (dates: number[]) => [...dates, 1].reduce(({ at, v }, t) => ({ at: t, v: v * (1 + t - at) }), { at: 0, v: 1 }).v;
/** The same for four parts of the year, given in hundredths. The product of the numbers 100 + g is a whole number and does not depend on their order. So it is rounded only once, to four decimals, and equal amounts look equal. */
export function coins(gaps: number[]): { v: number; exact: boolean } {
  const all = gaps.reduce((v, g) => v * (100 + g), 1);
  return { v: Math.floor((all + 5000) / 10000) / 10000, exact: all % 10000 === 0 };
}
export const fact =  (n: number): number => (n ? n * fact(n - 1) : 1);
/** q! (1 + 1/1! + ... + 1/q!), a whole number. */
export const whole = (q: number) => Array.from({ length: q + 1 }, (_, k) => fact(q) / fact(k)).reduce((a, b) => a + b, 0);
/** Nearly q! times what is missing to e after the term 1/q!: the first 39 of its terms. The others together are far smaller than an error of rounding. */
export function rest(q: number): number {
  let [sum, term] = [0, 1];
  for (let k = q + 1; k < q + 40; k++) sum += term /= k;
  return sum;
}
