"use client";

import { useState, type KeyboardEvent } from "react";
import { Said, round } from "../ana-shared/plot";
import { change, kind, pieces } from "./water";

const SAYS = { pit: "A pit.", peak: "A peak.", plain: "An ordinary place.", pass: "A pass." };

/** One corner with eight neighbours. Each can be lowered or lifted, and the change of the count is shown. */
export default function Around() {
  const [low, setLow] = useState([true, false, false, true, true, false, false, false]);
  const p = (i: number): [number, number] => [235 + 160 * Math.sin((i * Math.PI) / 4), 235 - 160 * Math.cos((i * Math.PI) / 4)];
  const flip = (i: number) => setLow(low.map((v, j) => (j === i ? !v : v)));
  const n = low.filter(Boolean).length;
  const pairs = low.filter((v, i) => v && low[(i + 1) % 8]).length;
  const r = pieces(low);
  const what = kind(low);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="group" aria-label="A corner and its eight neighbours">
          {low.map((v, i) => {
            const [a, b] = [p(i), p((i + 1) % 8)];
            const both = v && low[(i + 1) % 8];
            return (
              <g key={i}>
                {both && <path className="rl-wash" d={`M235 235L${round(a[0])} ${round(a[1])}L${round(b[0])} ${round(b[1])}Z`} />}
                <path className={both ? "rl-a" : "rl-thin"} d={`M${round(a[0])} ${round(a[1])}L${round(b[0])} ${round(b[1])}`} />
              </g>
            );
          })}
          {low.map((v, i) => (
            <path key={i} className={v ? "rl-a" : "rl-thin"} d={`M235 235L${round(p(i)[0])} ${round(p(i)[1])}`} />
          ))}
          <circle className="rl-dot--b" cx={235} cy={235} r={14} />
          {low.map((v, i) => (
            <g
              key={i}
              role="button"
              tabIndex={0}
              aria-pressed={v}
              aria-label={`Neighbour ${i + 1} is ${v ? "lower" : "higher"}`}
              style={{ cursor: "pointer" }}
              onClick={() => flip(i)}
              onKeyDown={(e: KeyboardEvent) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                flip(i);
              }}
            >
              <circle cx={round(p(i)[0])} cy={round(p(i)[1])} r={30} fill="transparent" />
              <circle className={v ? "rl-dot" : "rl-open"} cx={round(p(i)[0])} cy={round(p(i)[1])} r={15} />
            </g>
          ))}
        </svg>
        <Said tall="12em">
          <p className="big">
            {SAYS[what]} {what === "pass" && r > 2 ? `It counts ${r - 1} times.` : ""}
          </p>
          <p>
            1 corner, {n} {n === 1 ? "edge" : "edges"}, {pairs} {pairs === 1 ? "triangle" : "triangles"}: the count changes by 1 − {n} + {pairs} = {String(change(low)).replace("-", "−")}.
          </p>
          <p>{what === "pit" ? "No neighbour is lower." : what === "peak" ? "All neighbours are lower, and the ring is closed." : `The lower neighbours form ${r === 1 ? "one piece" : `${r} pieces`} of the ring.`}</p>
        </Said>
      </div>
      <p className="lab">Press a neighbour to lower it or to lift it. The filled ones are lower than the corner in the middle.</p>
    </>
  );
}
