"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../grp-permutations/perm";
import { ONE_DIE, WANTED, die, times } from "./series";
import { Poly } from "./poly";
import "./series.css";

const GIVEN = [
  { name: "one face changed", d: [[1, 2, 2, 4, 5, 6], ONE_DIE] },
  { name: "ordinary", d: [ONE_DIE, ONE_DIE] },
  { name: "the strange ones", d: [[1, 2, 2, 3, 3, 4], [1, 3, 4, 5, 6, 8]] },
];

/** Two dice of the reader's own, and how often each sum comes. */
export default function Dice() {
  const [d, set] = useState(GIVEN[0].d);
  const sums = times(die(d[0]), die(d[1]));
  const last = Math.max(12, sums.length - 1);
  const step = Math.min(27, 372 / (last + 1));
  const right = upTo(last + 1).filter((s) => (sums[s] ?? 0) === (WANTED[s] ?? 0));
  const all = right.length === last + 1;
  const plain = d.every((x) => [...x].sort((a, b) => a - b).join() === ONE_DIE.join());
  const low = d.flat().some((x) => x === 0);
  const often = Math.max(...sums);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.d.join() === d.join())} on={(i) => set(GIVEN[i].d)} label="Two dice to begin with" />
      {d.map((x, a) => (
        <p key={a} className="faces">
          <span>{a ? "The second:" : "The first:"}</span>
          {x.map((v, i) => (
            <Scrub key={i} value={v} min={0} max={9} px={18} label={`Die ${a + 1}, face ${i + 1}`} on={(z) => set(d.map((y, b) => (b === a ? y.map((w, j) => (j === i ? z : w)) : y)))} />
          ))}
        </p>
      ))}
      <div className="duo">
        <svg viewBox="0 0 400 226" className="art art--square sums" role="img" aria-label={`How often each sum comes: ${sums.map((k, s) => (k ? `${s}: ${k}` : "")).filter(Boolean).join(", ")}`}>
          {upTo(last + 1).map((s) => {
            const [x, k, w] = [14 + s * step, sums[s] ?? 0, WANTED[s] ?? 0];
            const u = 180 / Math.max(6, often);
            return (
              <g key={s}>
                <rect x={x + 2} y={194 - k * u} width={step - 4} height={k * u} className="sums__bar" />
                {w > 0 && <path className="sums__goal" d={`M${x} ${194 - w * u}H${x + step}`} />}
                {(last < 13 || s % 2 === 0) && <text x={x + step / 2} y={216}>{s}</text>}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{all ? (plain ? "Two ordinary dice." : "Nobody could tell them from ordinary dice by the sums.") : `The sum ${sums.findIndex((k, s) => k !== (WANTED[s] ?? 0)) >= 0 ? sums.findIndex((k, s) => k !== (WANTED[s] ?? 0)) : sums.length} gives them away.`}</p>
          <p>
            (<Poly p={die(d[0])} />) · (<Poly p={die(d[1])} />)
          </p>
          <p>
            = <Poly p={sums} />. {all ? (low ? "But a face with 0 is no longer allowed further down." : "") : "The orange lines show two ordinary dice."}
          </p>
        </div>
      </div>
    </>
  );
}
