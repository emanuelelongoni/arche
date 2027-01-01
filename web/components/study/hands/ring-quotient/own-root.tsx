"use client";

import { Choose, Scrub, kept } from "../kit";
import { poly } from "./integers";
import { elements, exchange, inverseOf, isZero, partner, rootsBelow, same, show as word, sumAndProduct, type Pair, type Rule } from "./pairs";
import "./cells.css";

/** The reader's own polynomial X² + cX + d modulo p, and the element they look at. */
const own = kept<Rule & { y: Pair }>({ p: 3, c: 0, d: 1, y: [1, 1] });
const GIVEN: Rule[] = [
  { p: 3, c: 0, d: 1 },
  { p: 5, c: 0, d: 1 },
  { p: 2, c: 1, d: 1 },
  { p: 3, c: 1, d: 1 },
];
const PRIMES = [2, 3, 5];
/** T - r with a root r, as X or X + 2. */
const factor = (p: number, r: number) => (r ? `(X + ${p - r})` : "X");

const minusRoot = (y: Pair) => (y[0] && y[1] ? `(T − (${word(y)}))` : isZero(y) ? "T" : `(T − ${word(y)})`);

/** Set X² + cX + d equal to zero over a small field: is there an inverse (`field`), and what happens when the two roots are exchanged (`roots`)? */
export default function OwnRoot({ show = "field" }: { show?: "field" | "roots" }) {
  const { y: last, ...rule } = own.use();
  const { p, c, d } = rule;
  const y: Pair = [last[0] % p, last[1] % p];
  const roots = rootsBelow(rule);
  const f = poly([d, c, 1]);
  const [inv, zero, z] = [inverseOf(rule, y), partner(rule, y), exchange(rule, y)];
  const [sum, product] = sumAndProduct(rule, y);
  const units = elements(p).filter((e) => inverseOf(rule, e)).length;
  const mate = show === "roots" ? z : inv ?? (isZero(y) ? undefined : zero);
  const other = exchange(rule, [0, 1]);
  return (
    <>
      <p className="big">
        {show === "field" ? "Set" : "Yours was"} <i>X</i>² + <Scrub value={c} min={0} max={p - 1} px={26} label="Coefficient of X" on={(v) => own.set({ c: v })} /> <i>X</i> + <Scrub value={d} min={0} max={p - 1} px={26} label="Constant coefficient" on={(v) => own.set({ d: v })} />
        {show === "field" ? " equal to zero" : ""} over ℤ/<Scrub value={PRIMES.indexOf(p)} min={0} max={2} px={30} label="The prime" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i], c: Math.min(c, PRIMES[i] - 1), d: Math.min(d, PRIMES[i] - 1) })} />.
      </p>
      <p>{show === "field" ? "These are all the elements. Press one, and see whether it has an inverse." : `${same(other, [0, 1]) ? "Its second root −x is x itself." : `Its roots x and ${word(other)} change places.`} Press an element, and see where it goes.`}</p>
      <Choose names={GIVEN.map((g) => `${poly([g.d, g.c, 1])}, mod ${g.p}`)} at={GIVEN.findIndex((g) => g.p === p && g.c === c && g.d === d)} on={(i) => own.set(GIVEN[i])} label="A polynomial to begin with" />
      <div className="places" style={{ "--n": p } as React.CSSProperties}>
        {elements(p).map((e) => (
          <button key={word(e)} type="button" aria-label={word(e)} data-now={same(e, y) || undefined} data-on={same(e, y) ? "full" : mate && same(e, mate) ? (show === "field" && !inv ? "none" : "part") : undefined} onClick={() => own.set({ y: e })}>
            {word(e)}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        {show === "field" ? (
          <>
            <p className="big">
              {isZero(y) ? "0 has no inverse, in no field either." : inv ? `(${word(y)}) · ${same(inv, y) ? "(itself)" : `(${word(inv)})`} = 1` : `(${word(y)}) · (${word(zero!)}) = 0. So ${word(y)} has no inverse.`}
            </p>
            <p>
              {roots.length
                ? `This is no field. ${f} is ${roots.length === 2 ? `${factor(p, roots[0])} · ${factor(p, roots[1])}` : roots[0] ? `${factor(p, roots[0])}²` : "X · X"} modulo ${p}, and only ${units} of the ${p * p} elements have an inverse.`
                : `This is a field with ${p * p} elements. ${f} has no root in ℤ/${p}, so it is irreducible, and each element except 0 has its inverse.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">{same(y, z) ? `${word(y)} stays where it is.` : `${word(y)} and ${word(z)} change places.`}</p>
            {!same(y, z) && <p>
              Their sum is {sum}, and their product is {product}. There is no x in either. So both are roots of {minusRoot(y)}{minusRoot(z)} = {poly([product, (p - sum) % p, 1], "T")}, and this equation does not tell them apart.
            </p>}
            <p>{same(other, [0, 1]) ? "Here x is its own partner. So nothing moves at all." : roots.length ? `Your ${f} is not irreducible, and even so the exchange respects sums and products.` : `Only ${p === 2 ? "0 and 1 stay" : `the ${p} constants stay`}.`}</p>
          </>
        )}
      </div>
    </>
  );
}
