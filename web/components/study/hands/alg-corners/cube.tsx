"use client";

import { useState, type KeyboardEvent } from "react";
import { closeUnder, fromShadows, leads, odd, vote } from "./laws";
import "../grp-solvable/solvable.css";
import "./corners.css";

const EIGHT = Array.from({ length: 8 }, (_, i) => i);
/** The first place is the bit with the value 4. */
const show = (r: number) => r.toString(2).padStart(3, "0");
const at = (r: number) => [58 + 150 * ((r >> 2) & 1) + 74 * ((r >> 1) & 1), 246 - 150 * (r & 1) - 52 * ((r >> 1) & 1)];
const EDGES = EIGHT.flatMap((a) => [1, 2, 4].filter((b) => !(a & b)).map((b) => [a, a | b]));

/** Rows with three places as corners of a cube, chosen by the reader. */
export default function Cube() {
  const [set, choose] = useState([0, 3, 5, 6]);
  const turn = (r: number) => choose(set.includes(r) ? set.filter((s) => s !== r) : [...set, r].sort());
  const ghosts = fromShadows(set).filter((r) => !set.includes(r));
  const out = leads(set, vote);
  const sum = leads(set, odd);
  const press = (r: number) => (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    turn(r);
  };
  return (
    <div className="duo">
      <div>
        <svg className="ac-cube" viewBox="0 0 320 280" role="group" aria-label="The eight rows as corners of a cube">
          {EDGES.map(([a, b]) => {
            const [[x, y], [u, v]] = [at(a), at(b)];
            return <line key={`${a}${b}`} x1={x} y1={y} x2={u} y2={v} />;
          })}
          {EIGHT.map((r) => {
            const [x, y] = at(r);
            return (
              <g key={r} role="button" tabIndex={0} aria-pressed={set.includes(r)} aria-label={`Row ${show(r)}`} data-on={set.includes(r) || undefined} data-ghost={ghosts.includes(r) || undefined} onClick={() => turn(r)} onKeyDown={press(r)}>
                <circle cx={x} cy={y} r={22} />
                <text x={x} y={y + 5}>
                  {show(r)}
                </text>
              </g>
            );
          })}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite">
        <div className="gs-list">
          <button type="button" disabled={!out} onClick={() => choose(closeUnder(set, vote))}>
            Add what the votes give
          </button>
          <button type="button" onClick={() => choose([])}>
            Begin again
          </button>
        </div>
        <p className="big">{!set.length ? "Press some corners." : ghosts.length ? `The shadows do not see that ${ghosts.map(show).join(", ")} ${ghosts.length > 1 ? "are" : "is"} missing.` : "The shadows on two places know this set."}</p>
        {set.length > 0 && (
          <>
            <p>{out ? `The vote leads out: ${out.map(show).join(", ")} give ${show(vote(out[0], out[1], out[2]))}.` : "Whichever three of the chosen rows vote, the result is a chosen row."}</p>
            <p>{sum ? `The sum leads out: ${sum.map(show).join(" + ")} = ${show(odd(sum[0], sum[1], sum[2]))} modulo 2.` : "Whichever three of the chosen rows one adds modulo 2, the result is a chosen row."}</p>
          </>
        )}
      </div>
    </div>
  );
}
