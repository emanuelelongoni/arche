"use client";

import { useState } from "react";
import { gcd } from "../numbers";
import { Frac, Scrub } from "../kit";
import { after, back, before, spot, word, type F } from "./fractions";
import "./size.css";

const LONG = 13;

/** The reader's fraction: its way back to the top, its word, its place in the walk and its two neighbours there. */
export default function OwnFraction() {
  const [f, set] = useState<F>([5, 8]);
  const g = gcd(...f);
  const low: F = [f[0] / g, f[1] / g];
  const way = back(low);
  const steps = way.length - 1;
  const shown = steps < LONG ? way : [...way.slice(0, LONG - 4), null, ...way.slice(-3)];
  const at = spot(low);
  const prev = before(low);
  return (
    <>
      <p>
        Your fraction: <Scrub label="Numerator" min={1} max={40} value={f[0]} on={(p) => set([p, f[1]])} /> divided by <Scrub label="Denominator" min={1} max={40} value={f[1]} on={(q) => set([f[0], q])} />
      </p>
      <ol className="wayback" aria-label="The way back to the top">
        {shown.map((x, i) =>
          x ? (
            <li key={i} data-side={x[0] === x[1] ? "top" : x[0] > x[1] ? "right" : "left"}>
              <Frac n={x[0]} d={x[1]} />
            </li>
          ) : (
            <li key={i}>…</li>
          ),
        )}
      </ol>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          <Frac n={low[0]} d={low[1]} /> comes at place {at.toLocaleString("en")}.
        </p>
        <p>
          {g > 1 && (
            <>
              In lowest terms it is <Frac n={low[0]} d={low[1]} />.{" "}
            </>
          )}
          {steps === 0 ? (
            "It stands at the top. Its word is empty, and nothing comes before it."
          ) : (
            <>
              It is {steps} step{steps === 1 ? "" : "s"} below the top. Its word is <span className="digits">{word(low)}</span>, read from the top down, with 0 for left and 1 for right. Before it comes <Frac n={prev[0]} d={prev[1]} />,
            </>
          )}{" "}
          {steps === 0 ? "After it comes " : "and after it "}
          <Frac n={after(low)[0]} d={after(low)[1]} />.
        </p>
      </div>
    </>
  );
}
