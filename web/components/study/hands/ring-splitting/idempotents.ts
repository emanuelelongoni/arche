// Idempotents of the integers modulo n, the powers of an element, and splitting to the end.
import { mod, upTo } from "../ring-quotient/integers.ts";

export const idempotents = (n: number) => upTo(n).filter((e) => mod(e * e, n) === e);
/** All products re modulo n, in the order of their size. */
export const multiples = (e: number, n: number) => [...new Set(upTo(n).map((r) => mod(r * e, n)))].sort((a, b) => a - b);

/** The different powers a, a², …; the step at which the circle begins and its length; and the exponent of the idempotent. */
export function run(a: number, n: number) {
  const list = [mod(a, n)];
  for (;;) {
    const next = mod(list.at(-1)! * a, n);
    const back = list.indexOf(next);
    if (back < 0) list.push(next);
    else {
      const [from, long] = [back + 1, list.length - back];
      return { list, from, long, at: Math.ceil(from / long) * long };
    }
  }
}
/** The idempotents that split the piece with the identity e: those inside it, without 0 and e. */
export const inside = (e: number, n: number) => idempotents(n).filter((f) => f && f !== e && mod(e * f, n) === f);
