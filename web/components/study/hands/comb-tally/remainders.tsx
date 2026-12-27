"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd, upTo } from "../grp-permutations/perm";
import "./tally.css";

/** The numbers from 0 to ab − 1, each at the place of its two remainders. */
export default function Remainders() {
  const [{ a, b }, set] = useState({ a: 4, b: 6 });
  const [t, till] = useState(Infinity);
  const last = Math.min(t, a * b - 1);
  const at = (r: number, s: number) => upTo(last + 1).filter((x) => x % a === r && x % b === s);
  const g = gcd(a, b);
  const all = upTo(a).flatMap((r) => upTo(b).map((s) => at(r, s).length));
  const [empty, most] = [all.filter((x) => !x).length, Math.max(...all)];
  const full = last === a * b - 1;
  return (
    <>
      <p>
        Remainders on division by <Scrub value={a} min={2} max={7} px={26} label="The first divisor" on={(v) => { till(Infinity); set({ a: v, b }); }} /> (rows) and by{" "}
        <Scrub value={b} min={2} max={9} px={26} label="The second divisor" on={(v) => { till(Infinity); set({ a, b: v }); }} /> (columns). The numbers from 0 to <Scrub value={last} min={0} max={a * b - 1} px={9} label="The last number that has been placed" on={till} /> have been placed.
      </p>
      <div className="duo">
        <div className="marks" style={{ "--n": b + 1 } as React.CSSProperties} role="img" aria-label={`A table with ${a} rows and ${b} columns, ${empty} places are empty`}>
          <span />
          {upTo(b).map((s) => <span key={s} className="marks__sum">{s}</span>)}
          {upTo(a).flatMap((r) => [
            <span key={`r${r}`} className="marks__sum">{r}</span>,
            ...upTo(b).map((s) => {
              const xs = at(r, s);
              return <span key={`${r} ${s}`} className={`marks__place ${xs.length > 1 ? "marks__twice" : xs.length ? "marks__on" : ""}`} style={xs.length > 1 ? { fontSize: "0.62em", lineHeight: 1.05, textAlign: "center" } : undefined}>{xs.join(" ")}</span>;
            }),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{!full ? `${last + 1} of ${a * b} numbers.` : empty ? `${empty} places are empty.` : "Every place is taken."}</p>
          <p>
            {!full
              ? most > 1 ? "Two numbers have met already." : "No two of them have met so far."
              : empty
                ? `There are ${a * b} numbers and as many places. But ${(a * b) / g} can be divided by ${a} and by ${b}, so 0 and ${(a * b) / g} lie at the same place, and others follow them. What is hit twice is missing elsewhere.`
                : `No two of the ${a * b} numbers lie at the same place, and there are only ${a} · ${b} places.`}
          </p>
          {full && <p>{empty ? `${a} and ${b} have the common factor ${g}.` : `${a} and ${b} have no common factor but 1.`}</p>}
        </div>
      </div>
    </>
  );
}
