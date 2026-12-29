"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { about, clamp } from "../numbers";
import { fact, rest, whole } from "./bank";
import "./series.css";

const [L, S] = [180, 600];
const big = (n: number) => String(n).replace(/\B(?=(\d{3})+$)/g, "\u202f");

/** The reader proposes a fraction for e. Multiplied by q! it is a whole number, and e is not. */
export default function YourFraction() {
  const [[p, q], set] = useState([19, 7]);
  const [W, r] = [whole(q), rest(q)];
  const yours = (fact(q) / q) * p;
  const X = (v: number) => L + v * S;
  const near = yours - W;
  return (
    <>
      <p>
        Somebody says that <i>e</i> is a fraction. Which one shall it be? <Scrub value={p} min={1} max={30} px={14} label="The numerator p" on={(v) => set([v, q])} /> over <Scrub value={q} min={1} max={9} px={26} label="The denominator q" on={(v) => set([clamp(Math.round(v * Math.E), 1, 30), v])} />
      </p>
      <p>Multiply everything by {q}! = {big(fact(q))}, and look at the numbers from {big(W)} to {big(W + 1)}.</p>
      <svg viewBox="0 0 960 190" className="art" role="img" aria-label={`The place of ${q}! e between two whole numbers`}>
        <path className="axis" d={`M60 90H900`} />
        <path className="between-them" d={`M${X(0)} 90H${X(1 / q)}`} />
        <path className="tick" d={`M${X(0)} 72V108M${X(1)} 72V108`} />
        <circle className="found" cx={X(r)} cy={90} r={8} />
        <text x={X(r)} y={56} textAnchor="middle">{q}! · e</text>
        <text x={X(0)} y={146} textAnchor="middle">{big(W)}</text>
        <text x={X(1)} y={146} textAnchor="middle">{big(W + 1)}</text>
        {near === 0 || near === 1 ? <circle className="dot-b" cx={X(near)} cy={90} r={8} /> : <path className="hop hop-b" d={near < 0 ? "M110 76L60 90L110 104" : "M850 76L900 90L850 104"} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          Your fraction becomes {big(yours)}, a whole number.
        </p>
        <p>
          But <i>e</i> becomes {big(W)} and a bit more, {about(r, 4)}. As the text shows, this is more than 0 and less than 1/{q}. There is no whole number between {big(W)} and {big(W + 1)}, so {p}/{q} is not <i>e</i>.
        </p>
        <p>{near < 0 ? "Yours lies to the left." : near > 1 ? "Yours lies to the right." : near === 0 ? "Yours is the left one of the two. It misses." : "Yours is the right one of the two. It misses."} Try another one.</p>
      </div>
    </>
  );
}
