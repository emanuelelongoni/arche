"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { view, type Vec } from "../grp-centres/space";
import { axis, made, moved, TET, TET_TURNS, whole } from "./solids";
import "./solids.css";

const at = ([x, y, z]: Vec, s = 1) => {
  const [u, v] = view([x * s, y * s, z * s], 62, 0.3);
  return [150 + 74 * u, 158 - 74 * v];
};
const xy = (p: number[]) => p.map((v) => v.toFixed(1)).join(" ");
const PAIRS = TET.flatMap((_, i) => TET.slice(i + 1).map((_, j) => [i, i + 1 + j]));
const NAMES = TET_TURNS.map((t) => t.name);

/** Two turns of a tetrahedron, and all turns that one gets from them. */
export default function TwoTurns() {
  const [a, first] = useState(0);
  const [b, second] = useState(3);
  const [seen, note] = useState<number[]>(() => [made(TET_TURNS[a].q, TET_TURNS[b].q).length]);
  const all = made(TET_TURNS[a].q, TET_TURNS[b].q);
  const pick = (i: number, j: number) => {
    first(i);
    second(j);
    const n = made(TET_TURNS[i].q, TET_TURNS[j].q).length;
    if (!seen.includes(n)) note([...seen, n].sort((x, y) => x - y));
  };
  const lines = all.flatMap((q) => axis(q) ?? []);
  return (
    <>
      <p>First turn</p>
      <Choose names={NAMES} at={a} on={(i) => pick(i, b)} label="First turn" />
      <p>Second turn</p>
      <Choose names={NAMES} at={b} on={(j) => pick(a, j)} label="Second turn" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square solid" role="img" aria-label={`A tetrahedron with the axes of ${all.length - 1} turns`}>
          {lines.map(({ at: v, half }, i) => (
            <path key={i} className={half ? "axis axis--half" : "axis"} d={`M${xy(at(v, half ? -1.35 : -1.1))}L${xy(at(v, half ? 1.35 : 2.05))}`} />
          ))}
          {PAIRS.map(([i, j]) => (
            <path key={`${i}${j}`} d={`M${xy(at(TET[i]))}L${xy(at(TET[j]))}`} />
          ))}
          {TET.map((v, i) => (
            <g key={i}>
              <circle cx={at(v)[0].toFixed(1)} cy={at(v)[1].toFixed(1)} r={13} />
              <text x={at(v)[0].toFixed(1)} y={(at(v)[1] + 6).toFixed(1)}>
                {i + 1}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            If one uses these two as often as one likes and in any order, one gets {all.length} turns, with the identity{all.length === 12 ? ". These are all." : ":"}
          </p>
          <p>{all.map((q) => whole(moved(q, TET))).join(", ")}</p>
          {seen.length > 0 && <p>Numbers that you have met: {seen.join(", ")}.</p>}
        </div>
      </div>
      <p>“half 12” turns about the axis through the middles of the edges 12 and 34. “third at 1” turns about the axis through the corner 1.</p>
    </>
  );
}
