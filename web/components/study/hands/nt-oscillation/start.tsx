"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { lift } from "./waves";

const [HALF, STEPS] = [0.4, 1600];
const [X, Y] = [(v: number) => 480 + 1150 * v, (h: number) => 190 - 85 * h];

/** The reader adds waves, and sees how high their sum climbs just before the time 0. */
export default function Start() {
  const [n, set] = useState(3);
  const { path, top } = useMemo(() => {
    const at = Array.from({ length: STEPS + 1 }, (_, i) => -HALF + (2 * HALF * i) / STEPS);
    const values = at.map((v) => lift(n, v));
    return { path: "M" + at.map((v, i) => `${X(v).toFixed(1)} ${Y(values[i]).toFixed(1)}`).join("L"), top: Math.max(...values) };
  }, [n]);
  const over = top > 1;
  return (
    <>
      <p>
        Take the first <Scrub value={n} min={1} max={300} px={4} label="The number of waves" on={set} /> {n === 1 ? "wave" : "waves"}.
      </p>
      <svg viewBox="0 0 960 372" className="art" role="img" aria-label="What the waves add to the drift, near the time 0">
        <path d="M20 190H940" className="axis" />
        <path d={`M20 ${Y(1)}H940`} className="goal" />
        <path d={`M${X(0)} 20V352`} className="guide" />
        <path d={path} className="hop hop-a" style={{ strokeWidth: 2.5 }} />
        <text x={20} y={Y(1) - 12} data-start="">
          here the drift is made up for
        </text>
        <text x={X(0) + 12} y={364} data-start="">
          u = 0
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{over ? `Together they lift the primes by ${dec(top)}, more than the drift.` : `Together they lift the primes by ${dec(top)}. The drift is 1.`}</p>
        <p>
          {over
            ? "If these waves come back to nearly this position at a late time, and the others keep quiet, the primes are ahead."
            : n < 21
              ? "Even all in step they could not make up for the drift. Their heights add up to less than 1."
              : "Their heights add up to more than 1, but they reach their highest points at slightly different moments."}{" "}
          {n > 1 && "The highest point lies just before 0."}
        </p>
      </div>
      <p className="hands__acts">
        {[10, 50, 300].map((k) => (
          <button key={k} type="button" className="drill__link" onClick={() => set(k)}>
            {k} waves
          </button>
        ))}
      </p>
    </>
  );
}
