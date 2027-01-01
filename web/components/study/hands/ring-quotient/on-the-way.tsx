"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, divisors, gcd, inverse, mod, upTo } from "./integers";
import "./cells.css";

const GIVEN = [
  { m: 12, n: 4 },
  { m: 30, n: 5 },
  { m: 27, n: 9 },
  { m: 10, n: 1 },
];

/** The ring map from Z/m to Z/n: which elements have an inverse above, and which get one below. */
export default function OnTheWay() {
  const [{ m, n }, set] = useState(GIVEN[0]);
  const [x, press] = useState(3);
  const at = Math.min(x, m - 1);
  const [above, below] = [inverse(at, m), inverse(at, n)];
  const y = mod(at, n);
  const gained = upTo(m).filter((k) => inverse(k, m) === null && inverse(k, n) !== null).length;
  const sizes = divisors(m);
  const go = (to: number) => set({ m: to, n: divisors(to).findLast((d) => d <= n)! });
  const columns = n < 3 ? 6 : n;
  return (
    <>
      <p>
        From ℤ/<Scrub value={m} min={1} max={36} label="The first modulus" on={go} /> to ℤ/
        <Scrub value={sizes.indexOf(n)} min={0} max={sizes.length - 1} px={26} label="The second modulus" show={(i) => sizes[i]} on={(i) => set({ m, n: sizes[i] })} />. Press an element above.
      </p>
      <Choose names={GIVEN.map((g) => `${g.m} to ${g.n}`)} at={GIVEN.findIndex((g) => g.m === m && g.n === n)} on={(i) => set(GIVEN[i])} label="A map to begin with" />
      <div className="places" style={{ "--n": Math.min(columns, 12), "--few": Math.min(columns, 6) } as React.CSSProperties}>
        {upTo(m).map((k) => {
          const on = inverse(k, m) !== null ? "full" : inverse(k, n) !== null ? "part" : undefined;
          return (
            <button key={k} type="button" aria-label={`${k}: ${on === "full" ? "a unit" : on ? "becomes a unit" : "never a unit"}`} data-on={on} data-now={k === at || undefined} onClick={() => press(k)}>
              {k}
            </button>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {above !== null ? `${at} is a unit above, and ${y} is one below.` : below !== null ? `${at} is no unit above, but ${y} is one below.` : `${at} is no unit above, and ${y} is none below.`}
        </p>
        <p>
          {above !== null ? `Above ${at} · ${above} = ${at * above}, and this is 1 modulo ${m}. ` : `Above, ${at} and ${m} have the common factor ${gcd(at, m)}. `}
          {below !== null ? (n === 1 ? "Below 1 = 0, and the only element is its own inverse." : `Below ${y} · ${below} = ${y * below}, and this is 1 modulo ${n}.`) : `Below, ${y} and ${n} still have the common factor ${gcd(y, n)}.`}
        </p>
        <p>{gained ? `In all, ${gained} ${gained === 1 ? "element gets" : "elements get"} an inverse only on the way. They have the light colour.` : "Here no element gets an inverse on the way."}</p>
      </div>
    </>
  );
}

const SIZES = [6, 8, 12, 30];
/** The map x -> ex of Z/n: it respects sums, and products exactly when e·e = e. */
export function Almost() {
  const [{ n, e }, set] = useState({ n: 12, e: 3 });
  const good = upTo(n).filter((k) => mod(k * k, n) === k);
  const [ok, sq] = [good.includes(e), mod(e * e, n)];
  const image = [...new Set(upTo(n).map((x) => mod(e * x, n)))].sort((a, b) => a - b);
  return (
    <>
      <p>
        Press a number <i>e</i> modulo <Scrub value={n} min={1} max={36} label="The modulus" on={(v) => set({ n: v, e: Math.min(e, v - 1) })} />. The map sends each <i>x</i> to <i>ex</i>. For which <i>e</i> does it respect products?
      </p>
      <Choose names={SIZES.map((s) => `mod ${s}`)} at={SIZES.indexOf(n)} on={(i) => set({ n: SIZES[i], e: Math.min(e, SIZES[i] - 1) })} label="A modulus to begin with" />
      <div className="places" style={{ "--n": 12, "--few": 6 } as React.CSSProperties}>
        {upTo(n).map((k) => (
          <button key={k} type="button" aria-label={`e = ${k}`} data-now={k === e || undefined} data-on={k === e ? (ok ? "full" : "none") : undefined} onClick={() => set({ n, e: k })}>
            {k}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {ok ? (e === 1 || n === 1 ? "Yes, and it sends 1 to 1. It is the identity." : e ? `Yes, and yet it sends 1 to ${e}.` : "Yes: everything goes to 0. But 1 goes to 0 too.") : "No."}
        </p>
        <p>
          {ok
            ? e > 1
              ? `For ex · ey = ${e * e}xy, and ${e * e} is ${e} modulo ${n}. The values are ${image.length > 6 ? `${image.slice(0, 4).join(", ")}, … , ${image.at(-1)}` : and(image)}. Among them ${e} acts as an identity: ${e} times any of them is itself.`
              : e
                ? "For this one all three conditions of a ring map hold."
                : n === 1
                  ? "Modulo 1 there is only the element 0, and it is 1."
                  : "Sums and products are respected, and still this is no ring map."
            : `Take x = y = 1. The product 1 goes to ${e}, but ${e} · ${e} is ${sq}${e * e === sq ? "" : ` modulo ${n}`}.`}
        </p>
        <p>{good.length < 3 ? (n === 1 ? "" : `Modulo ${n} only 0 and 1 will do. Try 6.`) : ok ? `Modulo ${n} there are ${good.length} such numbers.` : `But ${good.length} of the ${n} numbers will do.`}</p>
      </div>
    </>
  );
}
