"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { digits, mirror, realRoots, type P } from "./draw";
import "./draw.css";

const CASES = [
  { name: "seven corners", a: 1, b: -2, c: -1, eq: "t³ + t² − 2t − 1 = 0" },
  { name: "the cube root of 2", a: 0, b: 0, c: -2, eq: "t³ − 2 = 0" },
  { name: "nine corners", a: 0, b: -3, c: 1, eq: "t³ − 3t + 1 = 0" },
];
const [W, H, u, ox, oy] = [360, 330, 28, 180, 165];
const at = ([x, y]: P) => [ox + u * x, oy - u * y];

/** The reader turns the crease so that the first point stays on its line, until the second one meets its line too. */
export default function Fold() {
  const [i, setI] = useState(0);
  const [t, setT] = useState(0.5);
  const { a, b, c, eq } = CASES[i];
  const good = realRoots([c, b, a, 1]);
  const hit = good.find((r) => Math.abs(r - t) < 0.026);
  const s = hit ?? t;
  const v = -a * s - s * s;
  const [p, q]: P[] = [
    [a, 1],
    [c, b],
  ];
  const [p2, q2] = [mirror(p, s, v), mirror(q, s, v)];
  const line = (x: number): P => [x, s * x + v];
  const seg = (z: P, w: P) => `M${at(z).map((k) => k.toFixed(1)).join(" ")}L${at(w).map((k) => k.toFixed(1)).join(" ")}`;
  const off = Math.abs(q2[0] + c);
  return (
    <>
      <Choose names={CASES.map((k) => k.name)} at={i} on={(k) => (setI(k), setT(0.5))} label="A cubic equation" />
      <p>
        Turn the crease to a slope near <Scrub value={t} min={-2.5} max={2.5} step={0.05} px={6} label="Slope to try, before the crease goes to a solution very near" show={(v) => signed(Math.round(v * 100) / 100)} on={setT} />. If a solution is very near, the crease goes there. It always brings P onto the lower line.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art drw__clip" role="img" aria-label={hit === undefined ? "Q does not meet its line" : "Both points meet their lines"}>
          <path d={`M0 ${oy + u}H${W}`} className="drw__goal" />
          <path d={`M${ox - u * c} 0V${H}`} className="drw__goal" />
          <path d={seg(line(-9), line(9))} className="drw__crease" />
          <path d={seg(p, p2)} className="drw__dash" />
          <path d={seg(q, q2)} className="drw__dash" />
          {[p, q].map((z, k) => (
            <g key={k}>
              <circle cx={at(z)[0]} cy={at(z)[1]} r={6} className="drw__dot" />
              <text x={at(z)[0] + 14} y={at(z)[1] - 7} className="drw__no">
                {k ? "Q" : "P"}
              </text>
            </g>
          ))}
          <circle cx={at(p2)[0]} cy={at(p2)[1]} r={6} className="drw__root" />
          <circle cx={at(q2)[0]} cy={at(q2)[1]} r={6} className={hit === undefined ? "drw__open" : "drw__root"} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{hit === undefined ? "Only P is on its line." : "Both points are on their lines."}</p>
          <p>{hit === undefined ? `The slope is ${signed(Math.round(t * 100) / 100)}. Q comes to lie at the distance ${off.toFixed(2)} from its line.` : `The slope is ${digits(hit, 5)}, a solution of ${eq}.`}</p>
          <p>{good.length === 1 ? "One crease puts both points on their lines." : `${good.length} creases put both points on their lines.`}</p>
        </div>
      </div>
    </>
  );
}
