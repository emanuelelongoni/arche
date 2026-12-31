"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { factorial, hours, mod, refuted, stopped } from "./hours";
import { around } from "./parts";

const LAST = 8;
const big = (v: number) => (v > 9999 ? `${Math.floor(v / 1000)} ${String(v % 1000).padStart(3, "0")}` : `${v}`);

/** The reader proposes an integer, and the clocks with 1!, 2!, 3!, … hours answer. */
export default function Endless() {
  const [own, setOwn] = useState(0);
  const [x, setX] = useState(10);
  const at = refuted(x, own === 1, LAST);
  return (
    <>
      <Choose names={["0! + 1! + 2! + 3! + ···", "1 · 1! + 2 · 2! + 3 · 3! + ···"]} at={own} on={setOwn} label="The endless sum" />
      <p>
        Perhaps the sum is the integer <Scrub value={x} min={-30} max={999} px={6} label="Your integer" on={setX} />.
      </p>
      <div className="dials" style={{ "--dials": 8, "--dials-small": 4 } as CSSProperties}>
        {hours(LAST).map((i) => {
          const [m, f] = [i + 1, factorial(i + 1)];
          const [s, y] = [stopped(m, own === 1), mod(x, f)];
          const [a, b] = [around(s, f, 56), around(y, f, 56)];
          return (
            <div key={m} data-off={s !== y || undefined}>
              <svg viewBox="-70 -70 140 140" className="art art--square" aria-hidden="true">
                <circle r={62} className="axis" fill="none" />
                <path d={`M0 0L${a.join(" ")}`} className="hand" />
                <path d={`M0 0L${b.join(" ")}`} className="hand hand--own" />
              </svg>
              {big(f)}
              <br />
              <span className="lab">{s === y ? `both ${big(s)}` : `${big(s)}, not ${big(y)}`}</span>
            </div>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as CSSProperties}>
        <p className="big">
          {at ? (
            <>
              The clock with {at}! = {big(factorial(at))} {at === 1 ? "hour" : "hours"} refutes {signed(x)}.
            </>
          ) : (
            <>No clock here refutes {signed(x)}, and no other clock does.</>
          )}
        </p>
        <p>
          {at ? (
            <>
              There the sum, green, stands at {big(stopped(at, own === 1))}, and your integer, black, at {big(mod(x, factorial(at)))}. {at > 1 && (at === 2 ? "On the first clock they agree." : `On the ${at - 1} clocks before they agree.`)}
            </>
          ) : (
            <>
              Stopped before <i>m</i>! this sum is <i>m</i>! − 1, since <i>k</i> · <i>k</i>! = (<i>k</i> + 1)! − <i>k</i>!. On the clock with <i>m</i>! hours this is −1. And if <i>m</i> ≥ <i>n</i>, the clock with <i>n</i> hours takes its value from there.
            </>
          )}
        </p>
      </div>
    </>
  );
}
