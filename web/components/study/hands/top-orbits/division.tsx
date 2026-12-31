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
            const [ex, ey] = [(u - x) / d, (v - y) / d];
            const cls = i < t ? "rl-a" : "rl-b";
            // An arrow with its head. The two steps of a cycle of 2 bend to different sides, so that both can be seen.
            if (!small) {
              const bend = i >= t && p === 2 ? 40 : 0;
              const [cx, cy] = [(x + u) / 2 - ey * bend, (y + v) / 2 + ex * bend];
              const e = Math.hypot(u - cx, v - cy);
              const [fx, fy] = [(u - cx) / e, (v - cy) / e];
              const [hx, hy] = [u - fx * cut, v - fy * cut];
              return (
                <g key={i}>
                  <path className={cls} d={`M${round(x + ((cx - x) / e) * cut)} ${round(y + ((cy - y) / e) * cut)}Q${round(cx)} ${round(cy)} ${round(hx)} ${round(hy)}`} />
                  <path className={cls} d={`M${round(hx - 9 * fx - 5 * fy)} ${round(hy - 9 * fy + 5 * fx)}L${round(hx)} ${round(hy)}L${round(hx - 9 * fx + 5 * fy)} ${round(hy - 9 * fy - 5 * fx)}`} />
                </g>
              );
            }
            return d > 2 * cut && <path key={i} className={cls} d={`M${round(x + ex * cut)} ${round(y + ey * cut)}L${round(u - ex * cut)} ${round(v - ey * cut)}`} />;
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
