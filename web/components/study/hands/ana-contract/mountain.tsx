"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { atMost } from "../at-most";
import { dec } from "../numbers";
import { climb } from "./tents";
import "./contract.css";

const [L, S, N] = [40, 880, 1024];

/** The equation of the text with a factor of the reader's own in the place of 1/2. */
export default function Mountain() {
  const [twentieths, setC] = useState(10);
  const [n, setN] = useState(3);
  const c = twentieths / 20;
  const { line, low } = useMemo(() => {
    const ys = Array.from({ length: N + 1 }, (_, i) => climb(c, n, i / N));
    const [lo, hi] = [Math.min(0, ...ys), Math.max(0.5, ...ys)];
    const u = 270 / (hi - lo);
    return { line: `M${ys.map((y, i) => `${(L + (i / N) * S).toFixed(1)} ${(300 - (y - lo) * u).toFixed(1)}`).join("L")}`, low: 300 + lo * u };
  }, [c, n]);
  const good = Math.abs(c) < 1;
  const rest = good ? Math.abs(c) ** n / (2 * (1 - Math.abs(c))) : 0;
  return (
    <>
      <p>
        Put another factor into the equation: <i>f</i>(<i>x</i>) = <i>s</i>(<i>x</i>) + <Scrub value={twentieths} min={-19} max={22} px={10} label="The factor, in twentieths" show={(v) => dec(v / 20, 2)} on={setC} /> · <i>f</i>(2<i>x</i>). The walk from 0 after <Scrub value={n} min={0} max={10} px={20} label="Number of steps" on={setN} /> {n === 1 ? "step" : "steps"}, from <i>x</i> = 0 to <i>x</i> = 1:
      </p>
      <svg viewBox="0 0 960 330" className="art" role="img" aria-label={`The function after ${n} steps with the factor ${c}`}>
        <path className="axis" d={`M${L} ${low}H${L + S}`} />
        <path className="hop hop-a ridge" d={line} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">
          {!good ? "The theorem says nothing." : c === 0.25 ? "No mountain, but one smooth arch." : c === 0 ? "Only the tents." : "Exactly one such function."}
        </p>
        <p>
          {!good
            ? `The factor is not below 1, and the walk from 0 runs away. At ⅓ it has the value ${dec(climb(c, n, 1 / 3), 2)} now, and this grows beyond every bound.`
            : c === 0
              ? "The unknown has gone from the right side. One step from anywhere leads to the solution."
              : `The factor of the step is ${dec(Math.abs(c), 2)}. What you see misses the solution by ${rest < 1e-4 ? "less than 0.0001" : `at most ${atMost(rest, rest < 0.01 ? 4 : 2)}`}.`}
          {c === 0.25 && " From 0 to 1 the solution is 2x(1 − x). All the corners of the tents smooth each other out."}
        </p>
      </div>
    </>
  );
}
