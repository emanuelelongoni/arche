"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { TARGETS, digits } from "./draw";
import "./draw.css";

const length = (d: number) => (d >= 0.01 ? `${(d * 100).toFixed(1)} centimetres` : d >= 1e-3 ? `${(d * 1000).toFixed(1)} millimetres` : d >= 1e-6 ? `${(d * 1e6).toFixed(1)} thousandths of a millimetre` : `${(d * 1e9).toFixed(1)} millionths of a millimetre`);

/** Procedures that come close: the reader compares the error with the degree of what has been drawn. */
export default function Near() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(2);
  const t = TARGETS[i];
  // The number itself if it ends within eight places, and otherwise its first digits.
  const v = t.at(n);
  const shown = Math.abs(v * 1e8 - Math.round(v * 1e8)) < 1e-6 ? String(Number(v.toFixed(8))) : digits(v, 8);
  const err = Math.abs(t.at(n) - t.goal);
  return (
    <>
      <Choose names={TARGETS.map((t) => t.name)} at={i} on={setI} label="The number to be approached" />
      <p>
        Stop after <Scrub value={n} min={0} max={8} label="The number of rounds" on={setN} /> {n === 1 ? "round" : "rounds"}.
      </p>
      <div className="drw__stairs" aria-hidden="true">
        {Array.from({ length: 9 }, (_, k) => (
          <i key={k} className={k <= n ? "drw__step drw__step--on" : "drw__step"} style={{ height: `${10 + 3.1 * Math.log2(t.degree(k) + 1)}px` }} />
        ))}
      </div>
      <div aria-live="polite">
        <p className="big">
          {shown} has degree {t.degree(n)}.
        </p>
        <p>
          The goal is {digits(t.goal, 8)}, with degree {t.own}. On a drawing with the unit of one metre the difference is about {length(err)}.
        </p>
        <p>
          {t.own === 3
            ? "The error shrinks, but the degree is always a power of 2. It never becomes 3."
            : "The degree is 1 all the time, and the goal has degree 1 too. This number can be drawn, though not in this way."}
        </p>
      </div>
    </>
  );
}
