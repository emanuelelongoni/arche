"use client";

import { useRef, useState, type CSSProperties } from "react";
import { clamp } from "../numbers";
import { Choose, Grip } from "../kit";
import { box, cross, reached, rows, type Vec } from "./lattices";
import { Arrow, Points, pair, plane } from "./parts";

const N = 5;
const P = plane(N, 44);
const REACH = 4;

/** Two moves of a piece, the points that it reaches, and axes in which they are a box, repeated. */
export default function Axes() {
  const [[v, w], put] = useState<[Vec, Vec]>([[3, 1], [1, 2]]);
  const [view, look] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const b = box(v, w);
  const all = rows([v, w]);
  const move = (i: number, to: Vec) => {
    const c: Vec = [clamp(to[0], -REACH, REACH), clamp(to[1], -REACH, REACH)];
    put(i ? [v, c] : [c, w]);
  };
  // The second drawing has room for one box, and is as fine as that asks for.
  const high = b ? Math.max(b.a2 + 1, 7) : 7;
  const s = P.full / (high + 1);
  const spot = (k: number, l: number) => [s * (k + 1), P.full - s * (l + 0.5)] as const;
  const wide = Math.floor(P.full / s - 1);
  return (
    <>
      <p>Drag the two moves. Then look at the same points with other axes.</p>
      <Choose names={["usual axes", "fitting axes"]} at={view} on={look} label="The axes" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${P.full} ${P.full}`} className="art art--square" role="group" aria-label={view ? "The points in fitting axes" : "The points that the two moves reach"}>
          {view === 0 || !b ? (
            <>
              <Points n={N} p={P} on={(u) => reached(all, u)} />
              {[v, w].map((m, i) => (
                <g key={i}>
                  <Arrow from={P.at([0, 0])} to={P.at(m)} />
                  <Grip svg={svg} x={P.at(m)[0]} y={P.at(m)[1]} now={m[0]} min={-REACH} max={REACH} says={pair(m)} kind={i ? "b" : "a"} label={i ? "The second move" : "The first move"} move={(x, y) => move(i, P.from(x, y))} nudge={(d, up) => move(i, up ? [m[0], m[1] + d] : [m[0] + d, m[1]])} />
                </g>
              ))}
            </>
          ) : (
            <g className="mg-points">
              <rect className="mg-box" x={spot(0, 0)[0]} y={spot(0, b.a2)[1]} width={b.a1 * s} height={b.a2 * s} />
              {Array.from({ length: wide * (high + 1) }, (_, i) => {
                const [k, l] = [i % wide, Math.floor(i / wide)];
                const on = k % b.a1 === 0 && l % b.a2 === 0;
                return <circle key={i} cx={spot(k, l)[0]} cy={spot(k, l)[1]} r={on ? Math.min(8, s / 3) : Math.min(3, s / 8)} data-on={on || undefined} />;
              })}
            </g>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          {b ? (
            <>
              <p className="big">
                A box of {b.a1} by {b.a2}
              </p>
              <p>
                <i>y</i>₁ = {pair(b.y1)} and <i>y</i>₂ = {pair(b.y2)} are fitting axes. The piece reaches the points <i>ky</i>₁ + <i>ly</i>₂ for which {b.a1 > 1 && <>{b.a1} divides <i>k</i> and </>}
                {b.a2 > 1 ? <>{b.a2} divides <i>l</i></> : <><i>k</i> and <i>l</i> are whole</>}.
              </p>
              <p>{Math.abs(cross(v, w)) === 1 ? "It reaches every point." : `It reaches one point in ${Math.abs(cross(v, w))}.`}</p>
              {b.a1 > 1 && <p>All coordinates of your moves are multiples of {b.a1}. So at the points that the piece reaches every linear function takes only such values.</p>}
            </>
          ) : (
            <p className="big">
              {[...v, ...w].every((x) => x === 0)
                ? "Neither move leads away from (0, 0)."
                : "Both moves lie on one line through (0, 0). The piece stays on it, and no box is closed."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
