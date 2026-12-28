"use client";

import { Choose, Scrub, kept } from "../kit";
import { Ideal } from "./ideal";
import { Lines } from "./lines";
import { euclid, mirror, norm, primesTo, rootFor, say, withNorm, type Num, type Ring } from "./ring";
import "./grid.css";

const PRIMES = primesTo(113);
const FORMS: (Ring & { form: [string, string] })[] = [
  { t: 0, k: 1, sign: "i", form: ["", ""] },
  { t: 0, k: 2, sign: "√−2", form: ["", "2"] },
  { t: 1, k: 1, sign: "θ", form: ["xy", ""] },
  { t: 1, k: 2, sign: "θ", form: ["xy", "2"] },
  { t: 1, k: 3, sign: "θ", form: ["xy", "3"] },
];
const LAST: (typeof FORMS)[number] = { t: 0, k: 5, sign: "√−5", form: ["", "5"] };
const own = kept({ at: 1, p: 43 });

const Form = ({ f: [mid, k] }: { f: [string, string] }) => (
  <span style={{ whiteSpace: "nowrap" }}>
    <i>x</i>² + {mid && <><i>xy</i> + </>}
    {k}
    <i>y</i>²
  </span>
);
/** x² + xy + ky² with numbers in it. */
const put = ({ t, k }: Ring, [x, y]: Num) => {
  const b = (v: number) => (v < 0 ? `(−${-v})` : `${v}`);
  return `${b(x)}²${t ? ` + ${b(x)}·${b(y)}` : ""} + ${k > 1 ? `${k}·` : ""}${b(y)}²`;
};
/** The nicest of several pairs: positive entries if possible, otherwise small ones. */
const nice = (all: Num[]) => [...all].sort((a, b) => +(b[0] >= 0 && b[1] >= 0) - +(a[0] >= 0 && a[1] >= 0) || a[0] ** 2 + a[1] ** 2 - b[0] ** 2 - b[1] ** 2 || b[1] - a[1])[0];

/** Does p have the form? A root modulo p, Euclid's algorithm, and x and y. `five`: one of the five forms with division. `sixth`: x² + 5y², for the same p. */
export default function OwnForm({ show = "five" }: { show?: "five" | "sixth" }) {
  const { at, p } = own.use();
  const r = show === "sixth" ? LAST : FORMS[at];
  const a = rootFor(r, p);
  const found = nice(withNorm(r, p));
  const steps = a === null ? null : euclid(r, [p, 0], [a, 1]);
  const twice = show === "sixth" && a !== null && !found ? nice(withNorm(r, 2 * p)) : null;
  return (
    <>
      <p>
        Your prime number is <Scrub value={PRIMES.indexOf(p)} min={0} max={PRIMES.length - 1} px={14} label="The prime number" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i] })} />.{" "}
        {show === "sixth" && <>Now ask for <Form f={LAST.form} />.</>}
      </p>
      {show === "five" && <Choose names={FORMS.map((f, i) => <Form key={i} f={f.form} />)} at={at} on={(i) => own.set({ at: i })} label="The form" />}
      <div className="duo">
        <Ideal r={r} p={p} a={a} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {found ? `${p} = ${put(r, found)}.` : a === null ? `${p} does not have this form.` : `There is a root, and still ${p} does not have this form.`}
          </p>
          {a === null ? (
            <p>
              {r.t ? <>No number <i>a</i> + θ has a norm divisible by {p}. </> : <>No square is −{r.k} modulo {p}. </>}
              So there is no ideal to begin with, and the circle of the norm {p} goes through no point of the grid.
            </p>
          ) : (
            <>
              <p>
                {p} divides the norm of {say(r, [a, 1])}, which is {norm(r, [a, 1])}. The large points are the ideal of these two numbers.
              </p>
              {steps!.last ? (
                <>
                  <Lines r={r} lines={steps!.lines} />
                  <p>
                    So the last divisor, {say(r, steps!.last)}, has the norm {p}
                    {steps!.last.join() === found.join() ? "." : `. So has ${say(r, found)}${mirror(r, steps!.last).join() === found.join() ? ", its mirror image" : ""}.`}
                  </p>
                </>
              ) : found ? (
                <p>The ideal has one generator, {say(r, found)} or its mirror image. The division with the nearest point does not find it, because this grid has holes.</p>
              ) : (
                <p>
                  The circle passes between the points. No number has the norm {p}, so the ideal has no single generator. Its points nearest to 0 have the norm {2 * p} = {put(r, twice!)}.
                </p>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
