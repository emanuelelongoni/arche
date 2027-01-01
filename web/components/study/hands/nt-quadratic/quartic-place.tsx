"use client";

import { Choose, Scrub, kept } from "../kit";
import { mod, upTo } from "../nt-division/whole";
import { primes } from "../nt-whole/prime";
import { isSquareMod, quartic, reason, squareAt } from "./symbol";
import "../nt-division/division.css";
import "./quadratic.css";

const LIST = primes(47);
const own = kept({ p: 7 });
const other = kept({ p: 23 });

/** One place for the equations of the page: which of 2, 17 and 34 is a square there (`roots`), and which remainders y leaves in 2y² = x⁴ - 17z⁴ (`signs`). */
export default function QuarticPlace({ show = "roots" }: { show?: "roots" | "signs" }) {
  const store = show === "signs" ? other : own;
  const { p: chosen } = store.use();
  // the remainders tell nothing at 2
  const list = show === "signs" ? LIST.slice(1) : LIST;
  const p = list.includes(chosen) ? chosen : 7;
  const pick = (
    <Scrub value={list.indexOf(p)} min={0} max={list.length - 1} px={20} label="The prime number" show={(i) => list[i]} on={(i) => store.set({ p: list[i] })} />
  );
  const given = show === "roots" ? [7, 5, 2, 17] : [23, 19, 5, 17];
  const choose = <Choose names={given.map(String)} at={given.indexOf(p)} on={(i) => store.set({ p: given[i] })} label="A prime number to begin with" />;
  if (show === "roots") {
    const rows = [2, 17, 34].map((n) => {
      const ok = squareAt(n, p);
      const r = upTo(p).find((r) => r > 0 && mod(r * r - n, p) === 0);
      const text = ok
        ? p === 2
          ? "17 leaves the remainder 1 modulo 8"
          : `${r}² = ${n} ${r! * r! >= n ? "+" : "−"} ${Math.abs(r! * r! - n) / p} · ${p}`
        : n % p === 0
          ? `${p} divides it once`
          : p === 2
            ? ""
            : "no remainder has this square";
      return { n, ok, text };
    });
    const units = p !== 2 && p !== 17;
    return (
      <>
        <p>
          Your prime number is {pick}. Which of the three numbers has a square root in ℚ<sub>{p}</sub>?
        </p>
        {choose}
        <div className="duo">
          <div className="nt-list">
            {rows.flatMap(({ n, ok, text }) => [
              <span key={n} data-on={ok ? "yes" : undefined}>
                {n}
              </span>,
              <span key={`${n}y`} data-on={ok ? "yes" : undefined}>
                {ok ? "square" : "no"}
              </span>,
              <span key={`${n}t`} data-on={ok ? "yes" : undefined}>
                {text}
              </span>,
            ])}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
            <p className="big">
              {rows.filter((r) => r.ok).length === 3 ? "All three help." : `Only ${rows.find((r) => r.ok)!.n} helps.`}
            </p>
            <p>
              {!units
                ? `The prime ${p} divides two of the three numbers. So here one needs a reason of its own.`
                : rows.every((r) => r.ok)
                  ? "The product of two squares is a square. So if 2 and 17 are squares, 34 is one too."
                  : rows[2].ok
                    ? "Neither 2 nor 17 is a square, and so their product is one. All three cannot say no."
                    : "One of 2 and 17 is a square and the other is not. Then their product is none."}
            </p>
          </div>
        </div>
      </>
    );
  }
  const y = quartic(p);
  const r = p === 17 ? null : reason(p);
  const seventeen = p !== 17 && isSquareMod(17, p);
  return (
    <>
      <p>
        Your place is the prime {pick}. The cells are the remainders modulo {p}, and the full ones are left by the <i>y</i> of some solution of 2<i>y</i>² = <i>x</i>
        <sup>4</sup> − 17<i>z</i>
        <sup>4</sup> with <i>p</i>-adic integers <i>x</i> and <i>z</i> that <i>p</i> does not both divide.
      </p>
      {choose}
      <div className="duo">
        <div className="nt-cells nt-keep" style={{ "--keep": "15em" } as React.CSSProperties}>
          {upTo(p).map((w) => (
            <span key={w} className="nt-rest" data-on={y.includes(w) ? (p === 17 ? "odd" : "yes") : "no"}>
              {w}
            </span>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
          <p className="big">{p === 17 ? "Every solution has the sign −1." : "Every solution has the sign 1."}</p>
          <p>
            {p === 17
                ? "The remainders that occur are 3, 5, 6, 7, 10, 11, 12 and 14. These are exactly the ones that are not squares modulo 17."
                : seventeen
                  ? `Modulo ${p} the number 17 is a square. So the sign is 1 whatever y is${y.includes(0) ? `, also if ${p} divides y` : ""}.`
                  : `Modulo ${p} the number 17 is not a square. Then the cell 0 stays empty: ${p} never divides y. So y and 17 are units, and the sign is 1.`}
          </p>
          {r && (
            <p>
              {r.why === "two"
                ? `There is a solution because ${r.root}² leaves the same remainder as 2.`
                : r.why === "fourth"
                  ? `There is a solution with y = 0, because ${r.x}⁴ leaves the same remainder as 17.`
                  : `There is a solution near x = ${r.sol!.x}, y = ${r.sol!.y}, z = 1${r.why === "minus" ? ", found by counting, since −1 is not a square" : r.why === "i" ? ", found with an i" : ", because −34 is a square"}.`}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
