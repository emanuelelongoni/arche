"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { Field, LETTERS, view } from "./field";
import { down, smallest, up, type P } from "./small";
import "./helly.css";

const GIVEN: { name: string; p: P[] }[] = [
  { name: "nearly", p: [[0, 0], [1.8, 0], [0.9, 1.5]] },
  { name: "clearly not", p: [[-0.1, -0.2], [1.9, 0], [0.8, 1.8]] },
  { name: "together", p: [[0.1, 0.1], [1.6, 0], [0.9, 1.3]] },
];
const v = view(92, [0.9, 0.5]);

/** Three discs of radius 1. If they have no common point, three walls prove it. */
export default function OwnWalls() {
  const [p, set] = useState(GIVEN[0].p);
  const { c: z, r, by, t } = smallest(p);
  const apart = r > 1 + 1e-9;
  const digits = [3, 4, 6].find((n) => down(r * r, n) > 1) ?? 9;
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
          {apart ? (
            <>
              <p className="big">No common point.</p>
              <p>
                For every place <i>x</i> the number{" "}
                {by.map((i, k) => (
                  <span key={i}>
                    {k > 0 && " + "}
                    {dec(t[k])} |<i>x</i> − <i>{LETTERS[i]}</i>|²
                  </span>
                ))}{" "}
                is at least {dec(down(r * r, digits), digits)}. In a common point it would be at most 1.
              </p>
              <p>{by.length < 3 ? "Two of the discs are enough for this. Each amber wall has one of them behind it." : "Each amber wall has one disc behind it, and no place is behind all three."}</p>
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
