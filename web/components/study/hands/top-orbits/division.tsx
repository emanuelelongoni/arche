"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { division, rho } from "./walk";

const BASES = [10, 2];

/** The remainders of a division as an orbit, with its tail and its cycle. */
export default function Division() {
  const [m, setM] = useState(12);
  const [b, setB] = useState(0);
  const { tail, cycle, before, block } = division(1, m, BASES[b]);
  const [t, p] = [tail.length, cycle.length];
  const all = [...tail, ...cycle];
  const at = rho(t, p);
  const small = p > 16 || t > 5;
  // Long cycles have their points close together: the dots and the gaps shrink with the shortest step.
  const gap = Math.min(...all.map((_, i) => (i === t + p - 1 && p === 1 ? 99 : Math.hypot(...(at[i + 1] ?? at[t]).map((v, k) => v - at[i][k])))));
  const dot = Math.min(4, gap / 3);
  return (
    <>
      <p>
        Divide 1 by <Scrub value={m} min={2} max={128} px={7} label="The number by which 1 is divided" on={setM} />, with digits in base
      </p>
      <Choose names={["ten", "two"]} at={b} on={setB} label="The base" />
      <div className="duo">
        <svg viewBox="0 0 460 440" className="art art--square" role="img" aria-label={`The remainders: a tail of ${t} and a cycle of ${p}`}>
          {at.map(([x, y], i) => {
            const [u, v] = at[i + 1] ?? at[t];
            if (i === t + p - 1 && p === 1) return <circle key={i} className="rl-b" cx={x} cy={y - 34} r={24} />;
            const d = Math.hypot(u - x, v - y) || 1;
            const cut = small ? dot : 21;
            return d > 2 * cut && <path key={i} className={i < t ? "rl-a" : "rl-b"} d={`M${round(x + ((u - x) / d) * cut)} ${round(y + ((v - y) / d) * cut)}L${round(u - ((u - x) / d) * cut)} ${round(v - ((v - y) / d) * cut)}`} />;
          })}
          {at.map(([x, y], i) => (small ? <circle key={i} className={i < t ? "rl-dot--a" : "rl-dot--b"} cx={round(x)} cy={round(y)} r={Number(dot.toFixed(2))} /> : <text key={i} x={round(x)} y={round(y + 6)} textAnchor="middle">{all[i]}</text>))}
        </svg>
        <Said tall="17em">
          <p className="big">{t === 0 ? "No tail." : `A tail of ${t}.`} {p === 1 ? "The cycle is a single remainder." : `A cycle of ${p}.`}</p>
          <p>
            0.{t > 0 && <span>{before.join("")}</span>} <span style={{ textDecoration: "overline", overflowWrap: "anywhere" }}>{block.join("")}</span>
          </p>
          <p>{all.at(-1) === 0 ? "The remainder 0 follows itself for ever: the division comes to an end." : "The digits under the line are one block, and it is repeated for ever. The digits before the line come first and belong to no block."}</p>
          <p>
            {b === 0
              ? "Change the number 12. Find one with a tail of 2 and a cycle of 3. What do all numbers without a tail have in common?"
              : "Now try 7, 14, 28 and 56. Which part of the number is responsible for the tail?"}
          </p>
        </Said>
      </div>
    </>
  );
}
