"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { hours, mod } from "./hours";
import { count } from "./parts";

const GIVEN = [
  [2, 2],
  [2, 4],
  [6, 4],
  [2, 3],
];
const X = [90, 300, 510];

/** A group as points on a line, `on` those that are reached. */
function Row({ x, y, of, on }: { x: number; y: number; of: number[]; on: (h: number) => boolean }) {
  const gap = Math.min(26, 176 / Math.max(of.length, 1));
  return (
    <>
      {of.map((h, i) => (
        <circle key={h} cx={x + (i - (of.length - 1) / 2) * gap} cy={y} r={9} className={on(h) ? "dot-a" : "hole"} />
      ))}
    </>
  );
}

/** The elements that d kills beside the classes modulo d, on the sequence ℤ → ℤ → ℤ/k → 0. */
export default function TwoConstructions() {
  const [[d, k], set] = useState([2, 2]);
  const g = gcd(d, k);
  const killed = hours(k).filter((h) => mod(d * h, k) === 0);
  const reached = new Set(hours(d).map((h) => mod(k * h, d)));
  return (
    <>
      <p>
        Take the elements that <Scrub value={d} min={1} max={8} px={26} label="The number d" on={(v) => set([v, k])} /> kills, and on the other hand everything modulo {d}, on the clock with <Scrub value={k} min={1} max={8} px={26} label="The hours k" on={(v) => set([d, v])} /> {k === 1 ? "hour" : "hours"}.
      </p>
      <Choose names={GIVEN.map(([a, b]) => `${a} and ${b}`)} at={GIVEN.findIndex(([a, b]) => a === d && b === k)} on={(i) => set([GIVEN[i][0], GIVEN[i][1]])} label="Numbers to begin with" />
      <div className="duo">
        <svg viewBox="0 0 600 262" className="art" role="group" aria-label={`Of ${g} killed elements only 0 is reached. Of ${g} classes all are reached.`}>
          {[30, 126, 222].map((y, r) => (
            <g key={y}>
              {r === 0 ? (
                <>
                  <text x={X[0]} y={y + 6} className="cap">ℤ</text>
                  <text x={X[1]} y={y + 6} className="cap">ℤ</text>
                  <text x={X[2]} y={y + 6} className="cap">ℤ/{k}</text>
                </>
              ) : r === 1 ? (
                <>
                  <Row x={X[0]} y={y} of={[0]} on={() => true} />
                  <Row x={X[1]} y={y} of={[0]} on={() => true} />
                  <Row x={X[2]} y={y} of={killed} on={(h) => h === 0} />
                </>
              ) : (
                <>
                  <Row x={X[0]} y={y} of={hours(d)} on={() => true} />
                  <Row x={X[1]} y={y} of={hours(d)} on={(h) => !reached.has(h)} />
                  <Row x={X[2]} y={y} of={hours(g)} on={() => true} />
                </>
              )}
              {[0, 1].map((i) => (
                <g key={i}>
                  <path d={`M${X[i] + 94} ${y}H${X[i + 1] - 94}M${X[i + 1] - 101} ${y - 5}L${X[i + 1] - 94} ${y}L${X[i + 1] - 101} ${y + 5}`} className="goal" />
                  {!(r === 1) && i === 0 && (
                    <text x={(X[0] + X[1]) / 2} y={y - 12}>
                      {k}
                    </text>
                  )}
                </g>
              ))}
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p className="big">
            {g === 1 ? "Here the two agree, and nothing is wrong." : `On the clock both have ${g} elements.`}
          </p>
          <p>
            <i>Killed by {d}.</i> No integer except 0 is. {g === 1 ? `On the clock it is the same, so the middle row ends as it should.` : `So ${g === 2 ? "the hollow point is" : `the ${g - 1} hollow points are`} not reached, and the cokernel is not kept.`}
          </p>
          <p>
            <i>Modulo {d}.</i> Multiplication by {k} reaches {count(d / g, "class", "classes")} out of {d}, the hollow ones. What remains if these are set equal to 0 is what stands at the end.
          </p>
        </div>
      </div>
    </>
  );
}
