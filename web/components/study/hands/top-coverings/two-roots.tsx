"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { WALKS, angle, turns } from "./walks.ts";
import "./coverings.css";

const [OX, OY, U] = [190, 150, 38];
const [L, W, Y] = [80, 480, 336];
const PART = 60;
const HANDS = ["root of z − 2", "root of z + 2", "their product"];

/** Two square roots that are carried along a walk, and their product. */
export default function TwoRoots() {
  const [i, setI] = useState(0);
  const [at, setAt] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setAt(clamp(Math.round(v), 0, PART));
  const walk = WALKS[i];
  const s = at / PART;
  const [x, y] = walk.at(s);
  // half the angles, followed without a jump from the beginning
  const now = [angle(walk, 2, s) / 2, angle(walk, -2, s) / 2];
  const start = [angle(walk, 2, 0) / 2, angle(walk, -2, 0) / 2];
  const angles = [...now, now[0] + now[1]];
  const starts = [...start, start[0] + start[1]];
  const [p, q] = [turns(walk, 2), turns(walk, -2)];
  const done = at === PART;
  const back = [p, q, p + q].map((k) => k % 2 === 0);
  return (
    <>
      <p>A point z walks. On the right are the directions of the two roots and of their product. The thin arrows show the beginning.</p>
      <Choose names={WALKS.map((w) => w.name)} at={i} on={(k) => (setI(k), setAt(0))} label="The walk" />
      <svg ref={svg} viewBox="0 0 640 372" className="art cov" role="group" aria-label="A walk in the plane, and three arrows">
        <path className="wire" d={`M${OX - 2 * U} ${OY}H${OX + 2 * U}`} />
        {[-2, 2].map((c) => (
          <g key={c}>
            <circle className="knot" cx={OX + c * U} cy={OY} r="5" />
            <text x={OX + c * U} y={OY + 24} textAnchor="middle">
              {dec(c, 0)}
            </text>
          </g>
        ))}
        <path className="thin" d={`M${Array.from({ length: 121 }, (_, k) => walk.at(k / 120)).map(([a, b]) => `${(OX + U * a).toFixed(1)} ${(OY - U * b).toFixed(1)}`).join("L")}`} />
        <circle className="mine" cx={(OX + U * x).toFixed(1)} cy={(OY - U * y).toFixed(1)} r="8" />
        {HANDS.map((name, k) => {
          const [cx, cy] = [470, 48 + 92 * k];
          const hand = (a: number, r: number) => `M${cx} ${cy}L${(cx + r * Math.cos(a)).toFixed(1)} ${(cy - r * Math.sin(a)).toFixed(1)}`;
          return (
            <g key={name}>
              <circle className="thin" cx={cx} cy={cy} r="36" />
              <path className="thin" d={hand(starts[k], 36)} />
              <path className={k === 2 ? "walk" : "way"} d={hand(angles[k], 33)} />
              <text x={cx + 50} y={cy + 5} style={{ textAnchor: "start" }}>
                {name.replace("their ", "")}
              </text>
            </g>
          );
        })}
        <path className="guide" d={`M${L} ${Y}H${L + W}`} />
        <Grip svg={svg} x={L + (W * at) / PART} y={Y} now={at} min={0} max={PART} says={`${dec(s)} of the time`} kind="b" label="The walk of z" move={(v) => move(((v - L) * PART) / W)} nudge={(d) => move(at + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">{done ? HANDS.map((h, k) => `${h}: ${back[k] ? "back" : "other sign"}`).join("; ") : `${dec(s)} of the time of the walk has passed.`}</p>
        <p>{done ? `Turns around 2: ${dec(p, 0)}, around −2: ${dec(q, 0)}. ${walk.cuts ? "But this walk crosses the segment. If the segment is taken out, it is not allowed." : "This walk avoids the segment, so it goes equally often around both ends."}` : "Go to the end of the walk and compare the arrows."}</p>
      </div>
    </>
  );
}
