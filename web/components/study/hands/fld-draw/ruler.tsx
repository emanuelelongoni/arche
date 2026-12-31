"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { meet, type P } from "./draw";
import "./draw.css";

const [A, B, C, D]: P[] = [
  [60, 250],
  [300, 250],
  [120, 150],
  [230, 150],
];
/** A photograph: it keeps lines, and here it makes the parallel to AB run downhill. */
const photo = ([x, y]: P): P => {
  const w = 1 + 0.0024 * (x - 60);
  return [60 + (1.35 * (x - 60)) / w, 250 + ((y - 250) * 1.05) / w];
};

/** Five lines with a ruler halve a segment if a parallel is given. The same drawing in a photograph does not. */
export default function Ruler() {
  const [s, setS] = useState<P>([170, 60]);
  const [seen, setSeen] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  // S is the free point. SA and SB meet the parallel in E and F, AF and BE in X, and SX meets AB in the midpoint.
  const e = meet(s, A, C, D)!;
  const f = meet(s, B, C, D)!;
  const x = meet(A, f, B, e)!;
  const m = meet(s, x, A, B)!;
  const look = seen ? photo : (p: P) => p;
  const d = (p: P, q: P) => {
    const [a, b] = [look(p), look(q)];
    return `M${a.map((v) => v.toFixed(1)).join(" ")}L${b.map((v) => v.toFixed(1)).join(" ")}`;
  };
  const go = (x: number, y: number) => setS([Math.min(290, Math.max(70, x)), Math.min(115, Math.max(25, y))]);
  const [a2, b2, m2] = [look(A), look(B), look(m)];
  const share = (m2[0] - a2[0]) / (b2[0] - a2[0]);
  return (
    <>
      <Choose names={["The table", "A photograph of it"]} at={seen} on={setSeen} label="What you look at" />
      <p>{seen ? "Every line is still a line. Where two lines met on the table, their pictures meet in the picture of that point. Parallel lines may meet now." : "The line above is parallel to AB. Drag the free point S, or move it with the arrow keys."}</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 360 290" className="art" role="group" aria-label="A segment, a second line and five lines of a ruler">
          <path d={d(A, B)} className="drw__crease" />
          <path d={d([40, 150], [320, 150])} className="drw__crease" />
          {[d(s, A), d(s, B), d(A, f), d(B, e), d(s, m)].map((k, i) => (
            <path key={i} d={k} className="drw__thin" />
          ))}
          {([[A, "A"], [B, "B"]] as [P, string][]).map(([p, n]) => (
            <g key={n}>
              <circle cx={look(p)[0]} cy={look(p)[1]} r={5} className="drw__dot" />
              <text x={look(p)[0]} y={look(p)[1] + 24} className="drw__no">
                {n}
              </text>
            </g>
          ))}
          <circle cx={m2[0].toFixed(1)} cy={m2[1].toFixed(1)} r={6.5} className="drw__root" />
          {seen ? <circle cx={look(s)[0]} cy={look(s)[1]} r={5} className="drw__open" /> : <Grip svg={svg} x={s[0]} y={s[1]} now={Math.round(s[0])} kind="a" label="The free point S" move={go} nudge={(k, up) => (up ? go(s[0], s[1] - 6 * k) : go(s[0] + 6 * k, s[1]))} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{seen ? `The marked point divides the segment in the picture about in the ratio ${share.toFixed(2)} to ${(1 - share).toFixed(2)}.` : "The marked point is the midpoint of AB."}</p>
          <p>{seen ? "A ruler cannot know whether it draws on the table or on the photograph." : "Wherever S stands, the last line meets AB at the same place."}</p>
        </div>
      </div>
    </>
  );
}
