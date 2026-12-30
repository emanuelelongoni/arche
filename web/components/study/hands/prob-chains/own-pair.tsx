"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { after, distance, point, walk } from "./chains";
import "./chains.css";

const NETS: [string, number[][]][] = [["a ring of four", [[1, 3], [0, 2], [1, 3], [0, 2]]], ["with a shortcut", [[1, 3, 2], [0, 2], [1, 3, 0], [0, 2]]], ["a trap", [[1, 3], [0, 2], [2], [0, 2]]], ["two traps", [[0], [0, 2], [2], [0, 2]]]];
const AT = [[80, 60], [230, 60], [230, 200], [80, 200]], L = "ABCD";
/** Two walkers on a net of four places: where each can be after t steps. */
export default function OwnPair() {
  const [k, net] = useState(0);
  const [t, wait] = useState(1);
  const [a, first] = useState(0);
  const [b, second] = useState(1);
  const next = NETS[k][1], p = walk(next), d = (x: number) => (x < 1e-12 ? "0" : x < 0.00005 ? "positive, but less than 0.00005" : `about ${dec(x, 4)}`), u = after(p, point(4, a), t), v = after(p, point(4, b), t);
  let meet = 0;
  while (meet < 40 && !after(p, point(4, a), meet).some((x, i) => x > 0 && after(p, point(4, b), meet)[i] > 0)) meet++;
  return (
    <>
      <Choose names={NETS.map((n) => n[0])} at={k} on={net} label="Net" />
      <div className="duo duo--even">
        <svg viewBox="0 0 310 260" className="art" role="img" aria-label={`After ${t} steps the chances at A, B, C, D are about ${u.map((x) => dec(x, 3)).join(", ")} for the green walker and ${v.map((x) => dec(x, 3)).join(", ")} for the brown one.`}>
          {next.flatMap((to, x) => to.map((y) => {
            const [p, q] = [AT[x], AT[y]];
            if (x === y) return <path key={`${x}${y}`} className="ch-axis" d={`M${p[0] - 8} ${p[1] - 20}c-12 -34 28 -34 16 0`} />;
            const d = Math.hypot(q[0] - p[0], q[1] - p[1]), e = [(q[0] - p[0]) / d, (q[1] - p[1]) / d], both = next[y].includes(x) ? 5 : 0;
            const s = [p[0] + e[0] * 24 - e[1] * both, p[1] + e[1] * 24 + e[0] * both], f = [q[0] - e[0] * 26 - e[1] * both, q[1] - e[1] * 26 + e[0] * both];
            return <path key={`${x}${y}`} className="ch-axis" d={`M${s}L${f}M${f[0] - e[0] * 8 - e[1] * 5} ${f[1] - e[1] * 8 + e[0] * 5}L${f}L${f[0] - e[0] * 8 + e[1] * 5} ${f[1] - e[1] * 8 - e[0] * 5}`} />;
          }))}
          {AT.map(([x, y], i) => (
            <g key={i}>
              <circle className="ch-soft" cx={x} cy={y} r={20} />
              <text className="ch-text" x={x} y={y + 5}>{L[i]}</text>
              <rect className="ch-fa" x={x + (x < 150 ? -58 : 30)} y={(y + 20 - 46 * u[i]).toFixed(1)} width={12} height={(46 * u[i]).toFixed(1)} />
              <rect className="ch-fb" x={x + (x < 150 ? -43 : 45)} y={(y + 20 - 46 * v[i]).toFixed(1)} width={12} height={(46 * v[i]).toFixed(1)} />
            </g>
          ))}
        </svg>
        <div className="duo__say">
          <p>The green walker begins at</p>
          <Choose names={[...L]} at={a} on={first} label="Start of the green walker" />
          <p>The brown one begins at</p>
          <Choose names={[...L]} at={b} on={second} label="Start of the brown walker" />
        </div>
      </div>
      <Dial id="ch-pair-t" label={`After ${t} ${t === 1 ? "step" : "steps"}.`} value={t} min={0} max={30} on={wait} says={`${t} steps`} />
      <p aria-live="polite">The bars show how likely each walker is to be at each place. The largest difference that a set of places can have between the two chances is {d(distance(u, v))}. {meet === 40 ? "These two can never be at one place at the same time." : meet ? `They can be at one place at the same time after ${meet} ${meet === 1 ? "step" : "steps"} at the earliest.` : "They begin at the same place."}</p>
    </>
  );
}
