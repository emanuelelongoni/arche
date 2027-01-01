"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { listed, toggled } from "../set-maps/words";
import { upTo } from "../set-numbers/counting";
import { missed, together } from "./best";
import "./clocks.css";

const long = (n: number) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");
const r2 = (v: number) => Math.round(v * 100) / 100;

/** Some clocks side by side are again a clock, and one is always missing. */
export default function Clocks() {
  const [{ mine, k }, set] = useState({ mine: [4, 6], k: 1 });
  const L = together(mine);
  const m = missed(L);
  return (
    <>
      <p>Press the clocks that you want to put side by side.</p>
      <div className="dials">
        {upTo(11).map((i) => {
          const n = i + 2;
          const on = mine.includes(n);
          const point = (h: number, r: number) => `${r2(40 + r * Math.sin((2 * Math.PI * h) / n))} ${r2(40 - r * Math.cos((2 * Math.PI * h) / n))}`;
          return (
            <button key={n} type="button" aria-pressed={on} aria-label={`The clock with ${n} hours`} onClick={() => set({ mine: toggled(mine, n), k })}>
              <svg viewBox="0 0 80 80" className="art art--square" aria-hidden>
                <circle cx={40} cy={40} r={35} className="rim" />
                {upTo(n).map((h) => (
                  <path key={h} className="tick" d={`M${point(h, 29)}L${point(h, 34)}`} />
                ))}
                {on && <path className="hand" d={`M40 40L${point(k % n, 25)}`} />}
              </svg>
              {n}
            </button>
          );
        })}
      </div>
      <p>
        Go on to the hour <Scrub value={k} min={0} max={240} px={6} label="The hour" on={(v) => set({ mine, k: v })} />. {mine.length > 0 && `Your clocks show ${listed(mine.map((n) => k % n))}.`}
      </p>
      <div className="duo__say" style={{ "--say": "9em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{mine.length ? `Together: a clock with ${long(L)} hours.` : "No clock at all: this is the group with one element."}</p>
        <p>
          {mine.length > 1 && `After ${long(L)} hours, and not before, all of them stand at 0 again. `}
          {mine.length > 0 && `The numbers 0 and ${long(L)} look the same. `}
          The clock with {m} hours does not come from {mine.length ? "this one" : "it"}: {mine.length ? `after ${long(L)} hours it does not stand at 0, but at ${L % m}.` : "it tells 0 and 1 apart."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={m > 12} onClick={() => set({ mine: toggled(mine, m), k })}>
          {m > 12 ? `The clock with ${m} hours is not in the shop` : `Add the clock with ${m} hours`}
        </button>
      </p>
    </>
  );
}
