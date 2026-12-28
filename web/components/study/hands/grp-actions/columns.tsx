"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count } from "../grp-shared/board";
import { back, down } from "./beads";
import { choose, isPrime } from "./numbers";
import "./columns.css";

const ROWS = [2, 3, 5, 4];
const COLUMNS = 4;
const table = (rows: number, on: (r: number, c: number) => boolean) => Array.from({ length: rows }, (_, r) => Array.from({ length: COLUMNS }, (_, c) => on(r, c)));
const FIRST = [table(2, (r, c) => c === 0 || (r === 0 && c < 3)), table(3, (r, c) => c === 1 || (r + c === 2 && c !== 1) || (r === 0 && c === 3)), table(5, (r, c) => r === c), table(4, (r, c) => c < 2 && r % 2 === c)];

/** Choices from a table whose columns all turn at once. */
export default function Columns() {
  const [{ at, t }, put] = useState({ at: 1, t: FIRST[1] });
  const p = t.length;
  const taken = t.flat().filter(Boolean).length;
  const family = back(t, down);
  const whole = Array.from({ length: COLUMNS }, (_, c) => t.every((row) => row[c])).filter(Boolean).length;
  const all = choose(p * COLUMNS, taken);
  const stay = taken % p ? 0 : choose(COLUMNS, taken / p);
  // With four rows some choices are back after two turns.
  const twos = p === 4 && taken % 2 === 0 ? choose(2 * COLUMNS, taken / 2) - stay : 0;
  return (
    <>
      <p>Press a place to choose it, or to give it back. Then turn all the columns by one place.</p>
      <Choose names={ROWS.map((r) => `${r} rows`)} at={at} on={(i) => put({ at: i, t: FIRST[i] })} label="How many rows" />
      <div className="duo">
        <div className="cols" style={{ "--n": COLUMNS } as React.CSSProperties}>
          {t.map((row, r) => row.map((x, c) => <button key={`${r},${c}`} type="button" aria-pressed={x} aria-label={`Row ${r + 1}, column ${c + 1}`} onClick={() => put({ at, t: t.map((q, i) => q.map((y, j) => (i === r && j === c ? !y : y))) })} />))}
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
            <p className="big">
              {count(taken, "thing")} chosen. {family === 1 ? "No turn changes this choice." : `It is back after ${family} turns.`}
            </p>
            <p>
              {family === 1 ? (taken ? `It consists of ${count(whole, "whole column")}.` : "Nothing is chosen, and that is a choice too.") : family === p ? `Its family has ${p} members, one for each turn.` : `Its family has only ${family} members, although there are ${p} rows. That can happen because ${p} is not a prime.`}
            </p>
            <p>
              There are {all} ways to choose {taken} of the {p * COLUMNS}.{" "}
              {stay ? `Of these, ${stay} ${stay === 1 ? "consists" : "consist"} of whole columns.` : `None consists of whole columns, for ${p} does not divide ${taken}.`} {isPrime(p) ? (all === stay ? "There are no others." : `The other ${all - stay} fall into ${(all - stay) / p} ${all - stay === p ? "family" : "families"} of ${p}.`) : all === stay ? "There are no others." : twos ? `The other ${all - stay} do not all lie in families of 4: ${twos} of them are back after 2 turns.` : `The other ${all - stay} fall into families of 4, though 4 is no prime. With an even number chosen this can fail.`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => put({ at, t: down(t) })}>
              Turn
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
