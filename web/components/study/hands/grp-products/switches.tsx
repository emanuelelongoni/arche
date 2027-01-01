"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { upTo } from "../grp-cosets/groups";
import { and, count } from "../grp-cosets/said";
import "./switches.css";

/** A row without end: the first twelve switches, and what all the others do. */
interface Row {
  on: number[];
  rest: number;
}
const REST = ["all others off", "all others on", "of the others, every second one on"];
const first = (rest: number) => (rest === 0 ? [2, 3, 6] : rest === 1 ? upTo(12) : upTo(12).filter((i) => i % 2 === 0));
const own = kept<{ a: Row; b: Row }>({ a: { on: first(0), rest: 0 }, b: { on: first(1), rest: 1 } });

function Line({ row, name, put }: { row: Row; name: string; put: (r: Row) => void }) {
  return (
    <>
      <div className="switches" role="group" aria-label={name}>
        {upTo(12).map((i) => (
          <button key={i} type="button" aria-pressed={row.on.includes(i)} aria-label={`Switch ${i + 1}`} onClick={() => put({ ...row, on: row.on.includes(i) ? row.on.filter((x) => x !== i) : [...row.on, i].sort((a, b) => a - b) })}>
            {i + 1}
          </button>
        ))}
        <i>…</i>
      </div>
      <Choose names={REST} at={row.rest} on={(rest) => put({ on: first(rest), rest })} label={`The switches after the twelfth, ${name}`} />
    </>
  );
}

/** A state of the row that can be reached or not (`reach`), or two states that agree in the long run or not (`long`). */
export default function Switches({ show = "reach" }: { show?: "reach" | "long" }) {
  const { a, b } = own.use();
  const differ = upTo(12).filter((i) => a.on.includes(i) !== b.on.includes(i));
  const same = a.rest === b.rest;
  const places = differ.map((i) => i + 1);
  return (
    <>
      <Line row={a} name="the first state" put={(a) => own.set({ a })} />
      {show === "long" && <Line row={b} name="the second state" put={(b) => own.set({ b })} />}
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "reach" ? "7.5em" : "7em" } as CSSProperties}>
        {show === "reach" ? (
          a.rest === 0 ? (
            <>
              <p className="big">{a.on.length ? `You reach this state with ${count(a.on.length, "flip")}.` : "This is the state at the beginning."}</p>
              <p>
                {a.on.length ? `It is the sum of ${a.on.length === 1 ? "one state with one switch on" : `${a.on.length} states with one switch on each`}, in any order.` : "Nothing needs to be flipped."} A homomorphism out of W, the group of the states that can be reached, is known here as soon as one knows it for {a.on.length ? `the switch${a.on.length > 1 ? "es" : ""} ${and(a.on.map((i) => i + 1))}` : "nothing at all: it is the identity"}.
              </p>
            </>
          ) : (
            <>
              <p className="big">You will never reach this state.</p>
              <p>After any number of flips almost all switches are still off, but here {a.rest === 1 ? "all from the thirteenth on" : "infinitely many"} are on. The state lies in the product P, and not in the sum W.</p>
            </>
          )
        ) : same ? (
          <>
            <p className="big">Both give the same element of P/W.</p>
            <p>{places.length ? `They differ only at ${places.length === 1 ? "the place" : "the places"} ${and(places)}. With ${count(places.length, "flip")} one comes from one to the other.` : "They are equal."}</p>
          </>
        ) : (
          <>
            <p className="big">They give different elements of P/W.</p>
            <p>After the twelfth place they differ at {a.rest === 2 || b.rest === 2 ? "every second place" : "every place"}. No finite number of flips makes up for this.</p>
          </>
        )}
      </div>
    </>
  );
}
