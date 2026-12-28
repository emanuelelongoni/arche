"use client";

import { Choose, kept, signed } from "../kit";
import { at } from "./parts";
import { classes, reach, squareAt, symbol } from "./symbol";
import "../nt-division/division.css";
import "./quadratic.css";

const PLACES = [5, 7, 3, 2, 0];
const own = kept({ v: 5, i: 2, j: 1 });

/** All classes at one place: the table of the pairs, and for the pair that is touched a number z² - ax² in the class of b, if there is one. */
export default function Reached() {
  const { v, i, j } = own.use();
  const c = classes(v);
  const [a, b] = [c[i], c[j]];
  const r = reach(a, b, v);
  const row = c.filter((b) => symbol(a, b, v) > 0);
  const field = v ? `ℚ${"₂₃₅₇"["2357".indexOf(String(v))]}` : "the real numbers";
  return (
    <>
      <p>One number for each class modulo squares. Touch a pair: the row is <i>a</i>, the column is <i>b</i>.</p>
      <Choose names={PLACES.map((p) => (p ? `the place ${at(p)}` : "the place ∞"))} at={PLACES.indexOf(v)} on={(k) => own.set({ v: PLACES[k], i: PLACES[k] ? 2 : 1, j: 1 })} label="The place" />
      <div className="duo">
        <div className="nt-keep" style={{ "--keep": "20.5em" } as React.CSSProperties}>
          <div className={`nt-table${c.length > 4 ? " nt-table--low" : ""}`} style={{ width: c.length > 4 ? "100%" : undefined, gridTemplateColumns: `minmax(0, 2.4em) repeat(${c.length}, minmax(0, ${c.length > 4 ? "1fr" : "3.6em"}))` }}>
            <b />
            {c.map((b) => (
              <b key={b}>{signed(b)}</b>
            ))}
            {c.flatMap((a, i2) => [
              <b key={a}>{signed(a)}</b>,
              ...c.map((b, j2) => {
                const ok = symbol(a, b, v) > 0;
                return (
                  <button key={`${a} ${b}`} type="button" data-on={ok ? "holds" : "fails"} aria-pressed={i2 === i && j2 === j} aria-label={`a = ${a}, b = ${b}: ${ok ? "1" : "−1"}`} onClick={() => own.set({ i: i2, j: j2 })}>
                    {ok ? "1" : "−1"}
                  </button>
                );
              }),
            ])}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {signed(b)} is {r ? "" : "not "}reached with {signed(a)}.
          </p>
          <p>
            {r ? (
              <>
                {r.z}² − {a < 0 ? `(${signed(a)})` : a} · {r.x}² = {signed(r.m)}
                {r.m === b ? "" : `, and this is ${signed(b)} times a square in ${field}`}.
              </>
            ) : v ? (
              `No number z² − ax² in ${field} is ${signed(b)} times a square other than 0.`
            ) : (
              "A sum of two squares is not negative."
            )}
          </p>
          <p>
            {squareAt(a, v) ? (
              `Here a is a square, and every class is reached.`
            ) : (
              <>
                With a = {signed(a)} one reaches the classes of {row.map(signed).join(", ").replace(/, ([^,]*)$/, " and $1")}
                {row.length === 1 ? ". This is" : ". They are"} one half of all.
              </>
            )}
          </p>
          {!squareAt(a, v) && row.length < c.length && <p>Multiply two classes that are not reached: the product is reached.</p>}
        </div>
      </div>
    </>
  );
}
