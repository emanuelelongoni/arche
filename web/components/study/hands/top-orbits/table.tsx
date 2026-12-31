"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { table } from "./walk";

const FIRST = [9, 1, 8, 2, 7, 3];
const seat = (i: number, r = 140) => [230 + r * Math.sin((2 * Math.PI * i) / 6), 215 - r * Math.cos((2 * Math.PI * i) / 6)];

/** Six people at a round table replace their numbers by means, all at the same moment. */
export default function Table() {
  const [first, setFirst] = useState(FIRST);
  const [both, setBoth] = useState(0);
  const [n, setN] = useState(0);
  let x = first;
  for (let k = 0; k < n; k++) x = table(x, both === 1);
  const sum = first.reduce((a, b) => a + b, 0);
  const squares = (v: number[]) => v.reduce((a, b) => a + b * b, 0);
  const spread = Math.max(...x) - Math.min(...x);
  const shown = x.map((v) => dec(v, 2));
  const odd = Math.abs(first[0] + first[2] + first[4] - first[1] - first[3] - first[5]) / 3;
  return (
    <>
      <p>Everybody takes the mean of</p>
      <Choose names={["the own number and the right neighbour’s", "both neighbours’ numbers"]} at={both} on={(i) => (setBoth(i), setN(0))} label="Whose numbers count" />
      <div className="duo">
        <svg viewBox="0 0 460 430" className="art art--square" role="img" aria-label={`The numbers at the table: ${shown.join(", ")}`}>
          <circle className="rl-thin" cx={230} cy={215} r={95} />
          {x.map((v, i) => {
            const [cx, cy] = seat(i);
            return (
              <g key={i}>
                <circle className="rl-wash--b" cx={round(cx)} cy={round(cy)} r={round(12 + 4.6 * v)} />
                <text x={round(cx)} y={round(cy + 6)} textAnchor="middle">
                  {dec(v, n ? 2 : 0)}
                </text>
              </g>
            );
          })}
        </svg>
        <Said tall="17em">
          <p className="big">{n === 0 ? "Before the first step" : n === 1 ? "After one step" : `After ${n} steps`}</p>
          <p>
            The sum is {sum}, as before. The sum of the squares is {dec(squares(x), 2)}
            {n > 0 && `, and it was ${dec(squares(first), 0)} at the start`}.
          </p>
          <p>{n === 0 ? <>You may change the numbers: {first.map((v, i) => <span key={i}><Scrub value={v} min={0} max={9} px={16} label={`Number ${i + 1}`} on={(w) => setFirst(first.map((y, k) => (k === i ? w : y)))} />{i < 5 ? ", " : ""}</span>)}.</> : shown.every((v) => v === shown[0]) ? "All numbers agree now, as far as they are shown." : spread < 0.005 ? "No two of the numbers differ by as much as 0.005 now. Rounded, they can still look different." : both === 1 && n > 30 && odd > 0.005 && shown.every((v, i) => v === shown[i % 2]) ? "As far as it is shown, the sum of the squares has stopped falling, but the numbers have not come to rest. Rounded, every second person has the same number, and at each step the two rounded numbers change places." : "Go on. What will be the end?"}</p>
          <p className="hands__acts">
            <Act on={() => setN(n + 1)}>One step</Act>
            <Act on={() => setN(n + 20)} off={n > 400}>
              Twenty steps
            </Act>
            {n > 0 && <Act on={() => setN(0)}>Begin again</Act>}
          </p>
        </Said>
      </div>
    </>
  );
}
