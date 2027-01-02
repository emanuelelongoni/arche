"use client";

import { Choose, Scrub, kept } from "../kit";
import { count } from "./parts";
import { gcd, pay, upTo } from "./whole";
import "./division.css";

const own = kept({ a: 4, b: 7, turned: false });
const GIVEN = [
  { name: "4 and 7", a: 4, b: 7 },
  { name: "3 and 5", a: 3, b: 5 },
  { name: "a coin of 1", a: 1, b: 6 },
  { name: "both even", a: 4, b: 6 },
];

/** Two coins of the reader's own, and the row of amounts up to the last one that cannot be paid. The reader turns the row round and sees what meets what. */
export default function Coins() {
  const { a, b, turned } = own.use();
  const d = gcd(a, b);
  const top = a * b - a - b;
  // Without a common divisor the row ends at the last gap. Otherwise there is none, and a piece of the row is shown.
  const ends = d === 1 && top >= 0;
  const last = ends ? top : 15;
  const ok = (n: number) => pay(a, b, n) !== null;
  const row = upTo(last + 1);
  const gaps = row.filter((n) => !ok(n));
  const turn = ends && turned;
  return (
    <>
      <p>
        Your coins have the values <Scrub value={a} min={1} max={9} px={26} label="The first coin" on={(v) => own.set({ a: v })} /> and <Scrub value={b} min={1} max={9} px={26} label="The second coin" on={(v) => own.set({ b: v })} />. The dark amounts can be paid, the pale ones cannot.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="Coins to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">{ends ? `The last pale amount is ${top}.` : gaps.length ? "There is no last pale amount." : "Every amount can be paid."}</p>
        <p>
          {ends
            ? `From 0 to ${top} there are ${count(last + 1, "amount")}, and ${gaps.length === 1 ? "1 of them is" : `${gaps.length} of them are`} pale. Everything above ${top} can be paid.`
            : gaps.length
              ? `The row shows the beginning only. However far you go on, pale amounts come again and again.`
              : "With a coin of 1 nothing is missing. So there is no last pale amount at which the row could end, and it cannot be turned round."}
        </p>
      </div>
      <div className="hands__acts">
        <button type="button" className="drill__link" aria-pressed={turn} disabled={!ends} onClick={() => own.set({ turned: !turned })}>
          {turn ? "Take the second row away" : "Lay the same row below it, turned round"}
        </button>
      </div>
      <div className="nt-pairs nt-keep" style={{ "--keep": "160px" } as React.CSSProperties} role="img" aria-label={`${turn ? "Each amount, with the one below it in the turned row" : "The amounts"}: ${row.map((n) => (turn ? `${n} ${ok(n) ? "dark" : "pale"} over ${top - n} ${ok(top - n) ? "dark" : "pale"}` : `${n} ${ok(n) ? "dark" : "pale"}`)).join(", ")}`}>
        {row.map((n) => (
          <span key={n}>
            <b data-on={ok(n) || undefined}>{n}</b>
            {turn && <b data-on={ok(top - n) || undefined}>{top - n}</b>}
          </span>
        ))}
      </div>
    </>
  );
}
