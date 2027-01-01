"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { Field, LETTERS, view } from "./field";
import { smallest, up, type P } from "./small";
import "./helly.css";

const GIVEN: { name: string; p: P[] }[] = [
  { name: "nearly", p: [[0, 0], [1.8, 0], [0.9, 1.5]] },
  { name: "clearly not", p: [[-0.1, -0.2], [1.9, 0], [0.8, 1.8]] },
  { name: "together", p: [[0.1, 0.1], [1.6, 0], [0.9, 1.3]] },
];
const v = view(92, [0.9, 0.5]);

/** For three discs on the grid of the figure that have no common point: weights with few decimals and the exact sum 1, and a number greater than 1 that Σ tᵢ|x − sᵢ|² reaches everywhere with these weights. */
export function proof(s: readonly P[], t: readonly number[]) {
  for (let n = 2; ; n++) {
    const w = t.map((x) => Math.round(x * 10 ** n) / 10 ** n);
    w[w.length - 1] = 1 - w.slice(0, -1).reduce((a, b) => a + b, 0);
    const u = [0, 1].map((k) => s.reduce((a, q, i) => a + w[i] * q[k], 0));
    const least = s.reduce((a, q, i) => a + w[i] * ((u[0] - q[0]) ** 2 + (u[1] - q[1]) ** 2), 0);
    const digits = Math.max(3, n);
    const bound = Math.floor(least * 10 ** digits) / 10 ** digits;
    if (n > 9 || (bound > 1 && w.every((x) => x > 0))) return { w, n, bound, digits };
  }
}

/** Three discs of radius 1. If they have no common point, three walls prove it. */
export default function OwnWalls() {
  const [p, set] = useState(GIVEN[0].p);
  const { c: z, r, by, t } = smallest(p);
  const apart = r > 1 + 1e-9;
  const sure = apart ? proof(by.map((i) => p[i]), t) : null;
  return (
    <>
      <p>Pull the centres of the three discs. Each has the radius 1.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => String(x.p) === String(p))} on={(i) => set(GIVEN[i].p)} label="Three discs to begin with" />
      <div className="duo duo--even">
        <Field v={v} step={0.1} points={p} move={(i, q) => set(p.map((x, k) => (k === i ? q : x)))} says={apart ? "The three discs have no common point" : "The three discs have a common point"} over={<circle className="spot" cx={v.x(z)} cy={v.y(z)} r={5} />}>
          {p.map((q, i) => (
            <circle key={i} className="body" opacity={0.6} cx={v.x(q)} cy={v.y(q)} r={v.s} />
          ))}
          {p.map((q, i) => (
            <circle key={i} className="rim" cx={v.x(q)} cy={v.y(q)} r={v.s} />
          ))}
          {/* The wall of the disc around s is the line where |x − s|² − |x − z|² = 1. */}
          {apart && by.map((i) => <path key={i} className="rim rim--warm" d={v.line([2 * (z[0] - p[i][0]), 2 * (z[1] - p[i][1])], 1 - p[i][0] ** 2 - p[i][1] ** 2 + z[0] ** 2 + z[1] ** 2)} />)}
        </Field>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          {sure ? (
            <>
              <p className="big">No common point.</p>
              <p>
                For every place <i>x</i> the number{" "}
                {by.map((i, k) => (
                  <span key={i}>
                    {k > 0 && " + "}
                    {dec(sure.w[k], sure.n)} |<i>x</i> − <i>{LETTERS[i]}</i>|²
                  </span>
                ))}{" "}
                is at least {dec(sure.bound, sure.digits)}. The weights have the sum 1, so in a common point it would be at most 1.
              </p>
              <p>{by.length < 3 ? "Two of the discs are enough for this. Each amber wall has its own disc behind it." : "Each amber wall has its own disc behind it, and no place is behind all three."}</p>
            </>
          ) : (
            <>
              <p className="big">They have a common point.</p>
              <p>The hollow point is at most {dec(up(r))} away from each of the three centres. A single point is the whole proof.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
