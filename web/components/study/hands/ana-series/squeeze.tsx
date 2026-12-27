"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { between } from "./factorials";
import "./series.css";

const [LO, HI, L, S] = [2.38, 2.74, 30, 900];
const X = (v: number) => Math.round((L + ((v - LO) / (HI - LO)) * S) * 100) / 100;
const NS = [1, 2, 3, 5, 8, 13, 21, 34, 52, 80, 120, 200, 400, 1000];

/** For each n the unknown number C is caught between two others. */
export default function Squeeze() {
  const [i, set] = useState(1);
  const n = NS[i];
  const [lo, hi] = between(n);
  return (
    <>
      <p>
        Take the factorial of <Scrub value={i} min={0} max={NS.length - 1} px={26} label="Which factorial" show={(v) => NS[v]} on={set} />, and divide it by √<i>n</i> (<i>n</i>/<i>e</i>)<sup><i>n</i></sup>. How much do you know about <i>C</i>?
      </p>
      <svg viewBox="0 0 960 230" className="art" role="img" aria-label={`The interval for C from n = ${n}`}>
        {NS.slice(0, i + 1).map((m, k) => {
          const [a, b] = between(m);
          return <path key={m} className={k === i ? "caught caught-now" : "caught"} d={`M${X(a)} ${22 + k * 11}H${Math.max(X(b), X(a) + 1.5)}`} />;
        })}
        <path className="axis" d={`M${L} 190H${L + S}`} />
        {[2.4, 2.5, 2.6, 2.7].map((v) => (
          <text key={v} x={X(v)} y={222} textAnchor="middle">{dec(v, 1)}</text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p>For <i>n</i> = {n} the quotient is {dec(hi, 5)}.</p>
        <p className="big">So C lies between {dec(Math.floor(lo * 1e5) / 1e5, 5)} and {dec(Math.ceil(hi * 1e5) / 1e5, 5)}.</p>
        <p>{i < 5 ? "Take a larger factorial." : "Do you recognise the number? The factorials alone do not tell its name."}</p>
      </div>
    </>
  );
}
