"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { beyond } from "./near";

const X = (s: number) => 40 + 78 * s;
const Y = (v: number) => 290 - 250 * v;

/** The bell curve to the right of x, enlarged so that its slope at the edge is always the same. */
export default function Edge() {
  const [at, setAt] = useState(10);
  const x = at / 10;
  const { f, all, mean } = beyond(x);
  return (
    <>
      <p>
        The bell curve is cut off at <i>x</i> = <Scrub value={at} min={5} max={80} px={8} label="The edge, in tenths" show={(v) => dec(v / 10, 1)} on={setAt} />. We see only what lies to the right of it, with its height at the edge as 1 and the length 1/<i>x</i> as the unit.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 330" className="art art--square" role="img" aria-label={`The bell curve beyond ${dec(x, 1)} in the unit 1/x, and the curve of e to the minus s`}>
          <path className="axis" d="M40 20V290H450" />
          <path className="rl-wash" d={`${graph(f, X, Y, 0, 5.2, 120)}V290H40Z`} />
          <path className="rl-a" d={graph(f, X, Y, 0, 5.2, 120)} />
          <path className="rl-b" d={graph((s) => Math.exp(-s), X, Y, 0, 5.2, 120)} strokeDasharray="8 7" />
          <path className="rl-dash" d={`M${round(X(mean))} 290V${round(Y(f(mean)))}`} />
          <circle className="rl-dot" cx={round(X(mean))} cy={290} r="6" />
        </svg>
        <Said tall="14em">
          <p className="big">
            The average lies {dec(mean, 3)} units beyond the edge.
          </p>
          <p>
            That is {dec(mean / x, 3)} in the old measure. The dashed curve is e<sup>−<i>s</i></sup>, the same for every edge.
          </p>
          <p>
            The area is {dec(all, 3)}, and under the dashed curve it is 1. So the formula for the area beyond <i>x</i> is too large by {dec(100 * (1 / all - 1), 2)} per cent.
          </p>
          <p>{x < 3 ? "Move the edge outwards." : "Which is the first tenth of a unit at which the error is below two per cent?"}</p>
        </Said>
      </div>
    </>
  );
}
