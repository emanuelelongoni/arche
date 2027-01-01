"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { colour, rollings } from "./shuffles.ts";
import "./coverings.css";

const SIZES = [2, 3, 4, 5, 6];
const [NX, NY, U] = [16, 9, 36];
const [OX, OY] = [32 + 6 * U, 20 + 6 * U];

/** Squared paper that is rolled up to a torus with n squares. */
export default function RollUp() {
  const [i, setI] = useState(0);
  const [k, setK] = useState(0);
  const n = SIZES[i];
  const list = rollings(n);
  const way = list[k];
  const { c, d, r } = way;
  const at = (x: number, y: number) => `${OX + x * U} ${OY - y * U}`;
  const cells = Array.from({ length: NX * NY }, (_, j) => [(j % NX) - 6, Math.floor(j / NX) - 2]);
  return (
    <>
      <p>Two squares have the same number if they fall on each other. Choose how many squares remain, and look through all ways to roll up.</p>
      <Choose names={SIZES.map((m) => `${m} squares`)} at={i} on={(j) => (setI(j), setK(0))} label="How many squares remain" />
      <div className="rows">
        <Choose names={list.map((_, j) => `way ${j + 1}`)} at={k} on={setK} label="The ways to roll up" />
      </div>
      <svg viewBox="0 0 640 364" className="art cov apart" role="img" aria-label={`Squared paper with the numbers 1 to ${n}`}>
        {cells.map(([x, y]) => {
          const v = colour(way, x, y);
          const [px, py] = [OX + x * U, OY - (y + 1) * U];
          return (
            <g key={`${x},${y}`}>
              <rect className="cell" x={px} y={py} width={U} height={U} fill="var(--canopy)" fillOpacity={(0.08 + (0.62 * v) / (n - 1)).toFixed(2)} />
              <text className={v / (n - 1) > 0.6 ? "on" : undefined} x={px + U / 2} y={py + U / 2 + 5} textAnchor="middle">
                {v + 1}
              </text>
            </g>
          );
        })}
        <path className="walk" d={`M${at(0, 0)}L${at(c, 0)}L${at(c + r, d)}L${at(r, d)}Z`} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">
          Way {k + 1} of {list.length}. Allowed shifts: ({c}, 0), ({r}, {d}) and what one gets from them.
        </p>
        <p>Glue the opposite sides of the drawn parallelogram. This gives the torus with {n} squares.</p>
      </div>
    </>
  );
}
