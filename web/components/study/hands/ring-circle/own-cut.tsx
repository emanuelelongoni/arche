"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { Say } from "../ring-shared/parts";
import "./circle.css";

/** The image on the line, in quarters, or null for the point q itself. */
const own = kept<{ s: number | null }>({ s: 1.5 });
const GIVEN = [
  { name: "to the right", s: 1.5 },
  { name: "the lowest point", s: 0 },
  { name: "higher up", s: -2.25 },
  { name: "q itself", s: null },
];
const [CX, CY, R] = [220, 124, 90];
const MOST = 2.25;

/** The circle without its highest point q is a line: the reader pulls a point, or its image. */
export default function OwnCut() {
  const { s } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const p = s === null ? [0, 1] : [(2 * s) / (1 + s * s), (s * s - 1) / (1 + s * s)];
  const [px, py] = [CX + R * p[0], CY - R * p[1]].map((x) => Number(x.toFixed(2)));
  const put = (t: number) => own.set({ s: clamp(Math.round(t * 4) / 4, -MOST, MOST) });
  const pull = (x: number, y: number) => {
    const [a, b] = [x - CX, CY - y];
    const l = Math.hypot(a, b) || 1;
    // 1 − sin t; near q the image would be off the page.
    const f = 1 - b / l;
    if (f < 0.02) own.set({ s: null });
    else put(a / l / f);
  };
  const nudge = (d: number) => (s === null ? put(d > 0 ? -MOST : MOST) : Math.abs(s + d / 4) > MOST ? own.set({ s: null }) : put(s + d / 4));
  const n = s === null ? "" : signed(s);
  const minus = s === null ? "" : s ? `${s < 0 ? "+" : "−"} ${Math.abs(s)}` : "";
  const far = s === null ? 0 : s;
  return (
    <>
      <p>Pull the point of the circle, or its image on the line.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s === s)} on={(i) => own.set({ s: GIVEN[i].s })} label="A point to begin with" />
      <svg ref={svg} viewBox="0 0 440 250" className="art art--square" style={{ maxWidth: 600, margin: "0 auto" }} role="group" aria-label={s === null ? "The point q. The line through it is a tangent and does not meet the axis" : `The point with the coordinates ${p.map((x) => x.toFixed(2)).join(" and ")}, rounded, goes to ${s}`}>
        <path d={`M4 ${CY}H436`} className="axis" />
        <circle cx={CX} cy={CY} r={R} className="axis" />
        {[-2, -1, 0, 1, 2].map((k) => (
          <g key={k}>
            <path d={`M${CX + k * R} ${CY - 4}v8`} className="axis" />
            {k !== far && (
              <text x={CX + k * R} y={CY + 24} className="num--pale">
                {signed(k)}
              </text>
            )}
          </g>
        ))}
        {s === null ? <path d={`M30 ${CY - R}H410`} className="chord-b" /> : <path d={`M${CX} ${CY - R}L${Math.abs(s) < 1 ? `${px} ${py}` : `${CX + s * R} ${CY}`}`} className="chord-b" />}
        <circle cx={CX} cy={CY - R} r={8} className="hole" />
        <text x={CX} y={CY - R - 14} className="cap">
          q
        </text>
        {s !== null && (
          <text x={CX + s * R} y={CY + 28} className="num--goal">
            {n}
          </text>
        )}
        {s !== null && <Grip svg={svg} x={CX + s * R} y={CY} now={s} min={-MOST} max={MOST} kind="b" label="The image on the line" move={(x) => put((x - CX) / R)} nudge={(d) => put(s + d / 4)} />}
        <Grip svg={svg} x={px} y={py} now={s ?? 0} min={-MOST} max={MOST} says={s === null ? "the point q" : `the point with the image ${n}`} kind="a" label="The point of the circle" move={pull} nudge={nudge} />
      </svg>
      <Say high="7em">
        {s === null ? (
          <>
            <p className="big">The point that has been removed has no image.</p>
            <p>The line at q is a tangent and never meets the axis. Its function is 1 − sin t itself, with the zero q twice. In the new ring this is a unit, so it does not count as a factor.</p>
          </>
        ) : (
          <>
            <p className="big">
              On the circle this line has two zeros, and on the cut circle one.
            </p>
            <p>
              Its function is cos t{s ? ` ${s < 0 ? "+" : "−"} ${Math.abs(s) === 1 ? "" : `${Math.abs(s)} · `}(1 − sin t)` : ""}, and it is 0 at q and at your point. Divided by 1 − sin t it becomes s{minus && ` ${minus}`}, which is 0 only at your point.
            </p>
          </>
        )}
      </Say>
    </>
  );
}
