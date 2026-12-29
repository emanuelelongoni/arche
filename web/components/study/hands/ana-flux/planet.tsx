"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { pull } from "./fields";

const [X, Y] = [(r: number) => 24 + 215 * r, (g: number) => 250 - 118 * g];

/** The pull at each distance from the centre of a planet with a dense core. */
export default function Planet() {
  const [r, setR] = useState(20);
  const [q, setQ] = useState(3);
  const [k, core] = [0.55, q];
  const here = pull(r / 20, k, core);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 290" className="art" role="img" aria-label={`The pull at ${r * 5} percent of the radius is ${here.toFixed(2)} times that at the surface`}>
          <rect className="rl-wash" x={X(0)} y={250} width={X(1) - X(0)} height={14} />
          <rect className="rl-dot" x={X(0)} y={250} width={X(k) - X(0)} height={14} style={{ opacity: Math.min(1, 0.25 + 0.15 * core) }} />
          <path className="axis" d={`M${X(0)} 14V250H462`} />
          <path className="rl-dash" d={`M${X(0)} ${round(Y(1))}H${X(2)}`} />
          <path className="rl-a" fill="none" d={graph((v) => pull(v, k, core), X, Y, 0, 2)} />
          <path className="rl-thin" d={`M${round(X(r / 20))} 250V${round(Y(here))}`} />
          <circle className="rl-dot rl-dot--b" cx={round(X(r / 20))} cy={round(Y(here))} r={6} />
          <text x={X(0) + 14} y={284}>
            centre
          </text>
          <text x={X(1)} y={284} textAnchor="middle">
            surface
          </text>
        </svg>
        <Said tall="12em">
          <p>
            You are at <Scrub value={r} min={0} max={40} label="The distance from the centre" show={(v) => 5 * v} on={setR} /> percent of the radius from the centre. The core is <Scrub value={q} min={1} max={9} label="How dense the core is" on={setQ} /> times as dense as the rest.
          </p>
          <p className="big">The pull is {here.toFixed(2)} times that at the surface.</p>
          <p>{r > 20 ? "Out here the planet pulls like a point." : r === 20 ? "Go down, and see whether you become lighter." : here > 1 ? "Here you are heavier than on the surface." : "Only what is below you counts."}</p>
        </Said>
      </div>
      <p className="lab">The height of the curve is the strength of the pull. The dashed line is the strength at the surface.</p>
    </>
  );
}
