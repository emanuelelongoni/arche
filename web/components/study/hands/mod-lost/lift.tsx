"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Frac, Scrub, signed } from "../kit";
import { gcd } from "../numbers";
import { hours, mod } from "../mod-scalars/hours";
import { around } from "../mod-scalars/parts";

const GIVEN = [
  { name: "a quarter", n: 4, j: 1, k: 0 },
  { name: "the same, further up", n: 4, j: 1, k: 1 },
  { name: "a half, in 6x = 0", n: 6, j: 3, k: 0 },
  { name: "zero", n: 4, j: 0, k: 1 },
];
const [CX, CY, R, S] = [128, 150, 84, 46];

/** A solution of nx = 0 among the fractions modulo 1, a fraction over it, and what it misses by. */
export default function Lift() {
  const [{ n, j, k }, set] = useState({ n: 4, j: 1, k: 0 });
  const put = (o: Partial<{ n: number; j: number; k: number }>) =>
    set((s) => {
      const t = { ...s, ...o };
      return { ...t, j: mod(t.j, t.n) };
    });
  const miss = j + n * k;
  const [px, py] = around(j, n, R);
  const X = (v: number) => 416 + v * S;
  const at = X(j / n + k);
  return (
    <>
      <p>
        Solve <Scrub value={n} min={1} max={12} px={24} label="The factor n" on={(v) => put({ n: v })} /> <i>x</i> = 0 among the fractions modulo 1. {n === 1 ? "There is one solution." : `There are ${n} solutions.`}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && g.j === j && g.k === k)} on={(i) => set(GIVEN[i])} label="A solution to begin with" />
      <div className="duo">
        <svg viewBox="0 0 600 286" className="art" role="group" aria-label={`The solution ${j} over ${n} on the circle and the fraction ${j + n * k} over ${n} on the line`}>
          <circle cx={CX} cy={CY} r={R} className="axis" fill="none" />
          {hours(n).map((h) => {
            const [x, y] = around(h, n, R);
            return <circle key={h} cx={CX + x} cy={CY + y} r={h === j ? 10 : 6} className={h === j ? "dot-a" : "hour"} />;
          })}
          <path d={`M${X(-3.4)} ${CY}H${X(4)}`} className="axis" />
          {[-3, -2, -1, 0, 1, 2, 3].map((v) => (
            <g key={v}>
              <path d={`M${X(v)} ${CY - 8}V${CY + 8}`} className="axis" />
              <text x={X(v)} y={CY + 38}>
                {signed(v)}
              </text>
              <circle cx={X(v + j / n)} cy={CY} r={5} className="hour-c" />
            </g>
          ))}
          <path d={`M${CX + px} ${CY + py}Q${(CX + px + at) / 2} ${CY - 170} ${at} ${CY - 13}`} className="guide" />
          <circle cx={at} cy={CY} r={10} className="dot-a" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as CSSProperties}>
          <p>
            Take the solution <Scrub value={j} min={0} max={n - 1} px={26} label="Which solution" show={(v) => <Frac n={v} d={n} />} on={(v) => put({ j: v })} />. Over it lie many fractions. Choose the one that is {k < 0 ? "further down" : "further up"} by <Scrub value={k} min={-3} max={3} px={26} label="Whole turns" on={(v) => put({ k: v })} />, that is <Frac n={miss} d={n} />.
          </p>
          <p className="big">{miss === 0 ? `${n} · 0 = 0. Nothing is missed.` : <>{n} · <Frac n={miss} d={n} /> = {signed(miss)}. It misses by {signed(miss)}.</>}</p>
          <p>
            {j === 0
              ? miss === 0
                ? "The solution 0 comes from the solution 0 among the fractions."
                : "This fraction is no solution, but 0 lies over the same point, and it is one."
              : `Any other choice changes this by a multiple of ${n}. So it is never 0, and nothing over the point solves the equation.${gcd(j, n) > 1 ? ` The point already solves ${n / gcd(j, n)}x = 0.` : ""}`}
          </p>
        </div>
      </div>
    </>
  );
}
