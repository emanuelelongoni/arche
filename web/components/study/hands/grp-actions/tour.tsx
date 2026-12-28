"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { factorial, isPrime } from "./numbers";
import { back, onward, steps } from "./beads";
import "./tour.css";

const FIRST: Record<number, number[]> = { 5: [0, 1, 2, 4, 3], 6: [0, 1, 3, 4, 2, 5], 7: [0, 3, 1, 4, 6, 2, 5] };
const SIZES = [5, 6, 7];

/** A tour through points on a circle, made by the reader and turned. */
export default function Tour() {
  const [{ n, tour }, put] = useState({ n: 5, tour: FIRST[5] });
  const at = (i: number) => {
    const a = (2 * Math.PI * i) / n;
    return [Math.round(200 + 145 * Math.sin(a)), Math.round(190 - 145 * Math.cos(a))];
  };
  const done = tour.length === n;
  const long = done ? back(tour, onward) : 0;
  const alike = done && new Set(steps(tour)).size === 1;
  const press = (i: number) => {
    if (done) put({ n, tour: i ? [0, i] : [0] });
    else if (!tour.includes(i)) put({ n, tour: [...tour, i] });
  };
  return (
    <>
      <p>Press the points one after the other, in the order of a tour of your own. It begins at the top.</p>
      <Choose names={SIZES.map((s) => `${s} points`)} at={SIZES.indexOf(n)} on={(i) => put({ n: SIZES[i], tour: FIRST[SIZES[i]] })} label="How many points" />
      <div className="duo">
        <svg viewBox="0 0 400 380" className="art art--square tour">
          <path d={"M" + tour.map((i) => at(i).join(" ")).join("L") + (done ? "Z" : "")} className="hop hop-a" />
          {Array.from({ length: n }, (_, i) => {
            const [x, y] = at(i);
            return (
              <g key={i} role="button" tabIndex={0} aria-label={`Point ${i}`} transform={`translate(${x} ${y})`} onClick={() => press(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(i))}>
                <circle r={26} className="hit" />
                <circle r={10} className={tour.includes(i) ? "dot-a" : "hole"} />
                <text x={((x - 200) * 30) / 145} y={((y - 190) * 30) / 145 + 6} className="cap">
                  {i}
                </text>
              </g>
            );
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {done ? (
              <>
                <p className="big">{alike ? "Turned, it is the same tour." : `It has ${long} positions.`}</p>
                <p>
                  Its steps are {steps(tour).join(", ")}, counted in places round the circle. {alike ? "They are all alike, as they must be." : long < n ? `After ${long} ${long === 1 ? "turn" : "turns"} by one place they come in the same order again.` : "So a turn by one place makes another tour of it."}
                </p>
                <p>
                  {isPrime(n)
                    ? `There are ${factorial(n - 1)} tours, ${n - 1} of them stay, and the other ${factorial(n - 1) - n + 1} go in families of ${n}.`
                    : `Of the ${factorial(n - 1)} tours of six points only two stay, the ones with steps of 1 or of 5. And there are families with two and with three members. Can you find one?`}
                </p>
              </>
            ) : (
              <>
                <p className="big">
                  {tour.length} of {n} points.
                </p>
                <p>Go on to a point where the tour has not been.</p>
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={!done} onClick={() => put({ n, tour: onward(tour) })}>
              Turn by one place
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
