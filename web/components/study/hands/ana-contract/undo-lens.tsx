"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { dec } from "../numbers";
import { guesses, long } from "./bend";
import type { Vec } from "./copier";
import "./contract.css";

const [C, U] = [230, 200];
const at = (p: Vec) => `(${dec(p[0], 4)}, ${dec(p[1], 4)})`;

/** The reader pulls a place of the photograph. The walk finds the point of the scene, or leaves the disc. */
export default function UndoLens() {
  const [y, set] = useState<Vec>([0.6, 0.4]);
  const svg = useRef<SVGSVGElement>(null);
  const { walk, left } = guesses(y);
  const size = long(y);
  const p = walk.at(-1)!;
  const put = (a: number, b: number) => {
    const s = Math.hypot(a, b);
    // From outside the place is brought back to the edge, or a little inside.
    set(s > 1 ? [Math.trunc((a / s) * 50) / 50, Math.trunc((b / s) * 50) / 50] : [Math.round(a * 50) / 50, Math.round(b * 50) / 50]);
  };
  const four = walk.findIndex((q, k) => k > 0 && at(q) === at(p));
  return (
    <>
      <p>Pull the place on the photograph. The page walks to the point of the scene from which it came.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The disc, and the place on the photograph">
          <circle className="disc" cx={C} cy={C} r={U} />
          <circle className="reach" cx={C} cy={C} r={(U * 8) / 9} />
          <circle className="reach" cx={C} cy={C} r={(U * 2) / 3} />
          <path className="hop hop-a" d={`M${walk.map((q) => `${C + q[0] * U} ${C - q[1] * U}`).join("L")}`} />
          {walk.map((q, k) => (
            <circle key={k} className={k === walk.length - 1 && !left ? "found" : "dot-a"} cx={C + q[0] * U} cy={C - q[1] * U} r={k === walk.length - 1 && !left ? 8 : 4} />
          ))}
          <Grip svg={svg} x={C + y[0] * U} y={C - y[1] * U} now={y[0]} min={-1} max={1} says={`${dec(y[0], 2)}, ${dec(y[1], 2)}`} kind="b" label="The place on the photograph" move={(a, b) => put((a - C) / U, (C - b) / U)} nudge={(d, upright) => (upright ? put(y[0], y[1] + d / 50) : put(y[0] + d / 50, y[1]))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <i>y</i> = ({dec(y[0], 2)}, {dec(y[1], 2)}), and |<i>y</i>| = {dec(size, 3)}.
          </p>
          <p className="big">{left ? "No point of the scene lands here." : size === 0 ? "The middle stays where it is." : `It came from ${at(p)}.`}</p>
          {left ? (
            <p>
              Guess {walk.length - 1} lies outside of the disc, and there the walk is over. The lens sends the edge of the scene to |<i>y</i>| = <span className="fr"><sup>8</sup>⁄<sub>9</sub></span>, the outer dotted circle, and nothing farther out.
            </p>
          ) : (
            size > 0 && (
              <>
                <p>
                  The guesses: {walk.slice(1, 5).map((q) => at(q)).join(", ")}, … From guess {four} on, all four digits stand.
                </p>
                <p>{size <= 2 / 3 ? "The first step is not longer than ⅔, so it was clear beforehand that there is room." : "The first step is longer than ⅔. The statement on room promises nothing here, but the walk has room all the same."}</p>
              </>
            )
          )}
        </div>
      </div>
    </>
  );
}
