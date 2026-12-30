"use client";

import { useState } from "react";
import { LETTERS, joined, letter, tight, word } from "./cube.ts";
import "./coverings.css";

const AT: [number, number][] = [0, 1, 2, 3, 4, 5, 6, 7].map((p) => [170 + 220 * (p & 1) + 84 * ((p >> 1) & 1), 330 - 200 * (p >> 2) - 62 * ((p >> 1) & 1)]);
const EDGES = AT.flatMap((_, p) => joined(p).filter((q) => q > p).map((q) => [p, q]));
const SUB = "₀₁₂₃₄₅";
const show = (l: number) => `s${SUB[Math.abs(l)]}${l < 0 ? "⁻¹" : ""}`;

/** A spider on the edges of a cube, its thread, and its word. */
export default function Spider() {
  const [walk, setWalk] = useState([0]);
  const at = walk[walk.length - 1];
  const thread = tight(walk);
  const w = word(walk);
  const go = (p: number) => setWalk(tight([...walk, p]));
  return (
    <>
      <p>Lead the spider from corner to corner. The thin edges form a tree. On each of the five others the spider writes a letter. The thread is always pulled tight.</p>
      <div className="choose" role="group" aria-label="Go to a neighbouring corner">
        {joined(at).map((p) => (
          <button key={p} type="button" onClick={() => go(p)}>
            to {p + 1}
          </button>
        ))}
        <button type="button" onClick={() => setWalk([0])}>
          begin again
        </button>
      </div>
      <svg viewBox="0 0 640 380" className="art cov" role="img" aria-label={`A cube of wire. The spider is at corner ${at + 1}.`}>
        {EDGES.map(([p, q]) => (
          <path key={`${p}${q}`} className={letter(p, q) ? "a" : "thin"} d={`M${AT[p].join(" ")}L${AT[q].join(" ")}`} />
        ))}
        {LETTERS.map(([p, q], k) => {
          const [mx, my] = [0, 1].map((i) => Math.round(AT[p][i] * 4.2 + AT[q][i] * 5.8) / 10);
          const a = Math.atan2(AT[q][1] - AT[p][1], AT[q][0] - AT[p][0]);
          const wing = (s: number) => `${(mx - 11 * Math.cos(a + s)).toFixed(1)} ${(my - 11 * Math.sin(a + s)).toFixed(1)}`;
          return (
            <g key={k}>
              <path className="a" d={`M${wing(0.5)}L${mx} ${my}L${wing(-0.5)}`} />
              <text x={mx + (Math.abs(Math.sin(a)) > 0.3 ? 14 : 0)} y={my + (Math.abs(Math.sin(a)) > 0.3 ? 16 : -10)} textAnchor="middle">
                {show(k + 1)}
              </text>
            </g>
          );
        })}
        <path className="walk" d={`M${thread.map((p) => AT[p].join(" ")).join("L")}`} />
        {AT.map(([x, y], p) => (
          <g key={p}>
            <circle className={p === at ? "mine" : "open"} cx={x} cy={y} r="13" />
            <text className={p === at ? "on" : undefined} x={x} y={y + 5} textAnchor="middle">
              {p + 1}
            </text>
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">Word: {w.length ? w.map(show).join(" ") : "empty"}</p>
        <p>{at === 0 ? (w.length ? "The spider is at the beginning, but the thread is caught." : "The spider is at the beginning, and the thread is pulled in.") : "Go back to corner 1 to close the walk."}</p>
      </div>
    </>
  );
}
